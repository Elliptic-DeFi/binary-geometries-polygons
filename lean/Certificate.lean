module

public import Polygons

@[expose] public section
/-!
Exact scope of the Lean certificate. The dimension theorem for affine domains
and the passage to complex varieties are external to this statement.
-/
namespace Polygon
variable {m i a b : ℕ} {R : Type} [CommRing R]
def linePoint (i a b : ℕ) (t : R) (j : ℕ) : R :=
  if j=i then 0 else if j=a then t else if j=b then 1-t else 1

theorem boundaryParam (w : Around m i a b) (u : ℕ → R) :
    (System m u ∧ u i = 0) ↔
    ∃! t : R, ∀ j ≤ m+3, u j = linePoint i a b t j := by
  have ai : a ≠ i := by have h := w.ia; unfold adj at h; omega
  have bi : b ≠ i := by have h := w.ib; unfold adj at h; omega
  rw [sectionLine w]
  constructor
  · rintro ⟨hi,s,h⟩
    refine ⟨u a, ?_, ?_⟩
    · intro j hj
      by_cases ji : j=i
      · subst j; simp [linePoint,hi]
      by_cases ja : j=a
      · subst j; simp [linePoint,ai]
      by_cases jb : j=b
      · subst j
        simp only [linePoint,ite_eq_right bi,ite_eq_right w.ne.symm]
        exact eq_sub_of_add_eq (by rw [add_comm]; exact s)
      simp [linePoint,ji,ja,jb,h j hj ji ja jb]
    · intro t ht
      simpa [linePoint,ai] using (ht a w.ha).symm
  · rintro ⟨t,ht,_⟩
    refine ⟨by simpa [linePoint] using ht i w.hi,?_,?_⟩
    · rw [ht a w.ha,ht b w.hb]
      simp [linePoint,ai,bi,w.ne.symm]
    · intro j hj ji ja jb
      simpa [linePoint,ji,ja,jb] using ht j hj

theorem onlyEdges [Nontrivial R] {u : ℕ → R} (h : System m u)
    {j} (hi : i ≤ m+3) (hj : j ≤ m+3) (ne : i ≠ j)
    (zi : u i = 0) (zj : u j = 0) : adj m i j := by
  by_contra bad
  have hp : power m j i ≠ 0 := by
    intro e
    have ha := (power_zero.mp e).resolve_left ne.symm
    unfold adj at *
    omega
  have e := h j hj
  rw [hit zi hi hp,zj,add_zero] at e
  exact zero_ne_one e

theorem edgeExists (w : Around m i a b) (R : Type) [CommRing R] :
    ∃ u : ℕ → R, System m u ∧ u i = 0 ∧ u a = 0 := by
  have ai : a ≠ i := by have h := w.ia; unfold adj at h; omega
  refine ⟨linePoint i a b 0, (crossing w).mpr ?_⟩
  refine ⟨by simp [linePoint],by simp [linePoint,ai],?_⟩
  intro j _ ji ja
  simp [linePoint,ji,ja]

/-- Algebraic conditions verified by Lean. Coordinates above m+3 are ignored. -/
structure Certificate (K : Type) [CommRing K] (m : ℕ) : Prop where
  support : ∀ i j, power m i j = 0 ↔ i=j ∨ adj m i j
  prime : (equations K m 0 (m+3)).IsPrime
  middle : equations K m 0 (m+3) = equations K m 1 (m+2)
  identification : equations K m 0 (m+3) = ideal K m
  parameters : TwoParameters K m
  cycle : ∀ i ≤ m+3, ∃ a b, Around m i a b
  lines : ∀ {R : Type} [CommRing R] {i a b}, Around m i a b →
    ∀ u : ℕ → R, (System m u ∧ u i = 0) ↔
      ∃! t : R, ∀ j ≤ m+3, u j = linePoint i a b t j
  point : ∀ {R : Type} [CommRing R] {i a b}, Around m i a b →
    ∀ u : ℕ → R, (System m u ∧ u i = 0 ∧ u a = 0) ↔
      (u i = 0 ∧ u a = 0 ∧ ∀ j ≤ m+3, j ≠ i → j ≠ a → u j = 1)
  existsPoint : ∀ {i a b}, Around m i a b →
    ∃ u : ℕ → K, System m u ∧ u i = 0 ∧ u a = 0
  noOtherPairs : ∀ {u : ℕ → K}, System m u → ∀ {i j}, i ≤ m+3 → j ≤ m+3 →
    i ≠ j → u i = 0 → u j = 0 → adj m i j

theorem allPolygons (K : Type) [CommRing K] [IsDomain K] (m : ℕ) :
    Certificate K m where
  support := fun _ _ => power_zero
  prime := equationsPrime K m
  middle := generators K m
  identification := eqIdeal K m
  parameters := rationalSurface K m
  cycle := fun _ hi => ⟨_,_,neighbors hi⟩
  lines := fun w u => boundaryParam w u
  point := fun w _ => crossing w
  existsPoint := fun w => edgeExists w K
  noOtherPairs := by
    intro u h i j hi hj ne zi zj
    exact onlyEdges h hi hj ne zi zj

theorem heptagon (K : Type) [CommRing K] [IsDomain K] : Certificate K 3 :=
  allPolygons K 3

end Polygon
