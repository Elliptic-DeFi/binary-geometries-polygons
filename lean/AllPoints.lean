module
public import AllCycle
@[expose] public section
noncomputable section
namespace Cycles
open Lam Polygon MvPolynomial
variable {m : ℕ}

def extend (u : Point (m+4)) (i : ℕ) : ℂ := if h : i < m+4 then u ⟨i,h⟩ else 0
@[simp] theorem extAt (u : Point (m+4)) (i : Fin (m+4)) : extend u i.val = u i := by
  simp [extend]

theorem system (u : Point (m+4)) : u ∈ V m ↔ System m (extend u) := by
  have eq (i : Fin (m+4)) : mon m (extend u) (power m i.val) = ∏ j, u j ^ E m i j := by
    unfold mon
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by simp [E]
  constructor
  · intro h i hi
    let j : Fin (m+4) := ⟨i,by omega⟩
    change extend u j.val + mon m (extend u) (power m j.val) = 1
    rw [eq,extAt]; exact h j
  · intro h i
    have hi := h i.val (by omega)
    rwa [eq,extAt] at hi

theorem zeros : V m = zeroLocus ℂ (equations ℂ m 0 (m+3)) := by
  ext u
  rw [system, equations, zeroLocus_span]
  have ev (i : ℕ) : aeval u (varAt ℂ m i) = extend u i := by
    unfold varAt extend
    split <;> simp_all
  have eq (i : ℕ) :
      aeval u (varAt ℂ m i + mon m (varAt ℂ m) (power m i) - 1) = 0 ↔
      extend u i + mon m (extend u) (power m i) = 1 := by
    simp only [mon,map_sub,map_one,map_add,map_prod,map_pow,ev,sub_eq_zero]
  constructor
  · rintro h p ⟨i,_,hi,rfl⟩
    exact (eq i).mpr (h i hi)
  · intro h i hi
    exact (eq i).mp (h _ ⟨i,Nat.zero_le _,hi,rfl⟩)

theorem van : vanishingIdeal ℂ (V m) = ideal ℂ m := by
  have :=  (allPolygons ℂ m).prime
  rw [zeros, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  exact (allPolygons ℂ m).identification

theorem primeV : Irred (V m) := by
  unfold Irred
  rw [van, ← (allPolygons ℂ m).identification]
  exact (allPolygons ℂ m).prime

def line {R : Type} [CommRing R] (i : Fin (m+4)) (t : R) (j : Fin (m+4)) :=
  linePoint i.val (nextV i).val (prevV i).val t j.val

theorem onLine (i : Fin (m+4)) (t : ℂ) : line i t ∈ F m {i} := by
  have h := ((allPolygons ℂ m).lines (around i) (extend (line i t))).mpr (by
    refine ⟨t, ?_, ?_⟩
    · intro j hj
      exact extAt (line i t) ⟨j,by omega⟩
    · intro y hy
      have e := hy _ (around i).ha
      have ne : (nextV i).val ≠ i.val := distinct i
      rw [extAt] at e
      simpa [line,linePoint,ne] using e.symm)
  exact ⟨(system _).mpr h.1, by simpa using h.2⟩

theorem singleton (i : Fin (m+4)) : F m {i} = Set.range (line (R := ℂ) i) := by
  ext u
  constructor
  · rintro ⟨hu,hz⟩
    obtain ⟨t,ht,_⟩ := ((allPolygons ℂ m).lines (around i) (extend u)).mp
      ⟨(system u).mp hu, by rw [extAt]; exact hz i (by simp)⟩
    exact ⟨t,funext fun j => (ht j.val (by omega)).symm.trans (extAt u j)⟩
  · rintro ⟨t,rfl⟩
    exact onLine i t

theorem edge (i : Fin (m+4)) : F m {i,nextV i} = {line i (0:ℂ)} := by
  ext u
  constructor
  · rintro ⟨hu,hz⟩
    have hi : u ∈ F m {i} := ⟨hu, by simpa using hz i (by simp)⟩
    rw [singleton] at hi
    obtain ⟨t,rfl⟩ := hi
    have ne : (nextV i).val ≠ i.val := distinct i
    have ht : t = 0 := by simpa [line,linePoint,ne] using hz (nextV i) (by simp)
    rw [ht]; rfl
  · rintro (rfl : u = _)
    exact ⟨(onLine i 0).1, by simp [line,linePoint]⟩

theorem casesD {S : Finset (Fin (m+4))} (h : D m S) :
    S = ∅ ∨ (∃ i, S = {i}) ∨ ∃ i, S = {i,nextV i} := by
  rcases h with h|⟨i,j,rfl,h⟩
  · by_cases e : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp e)
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp (by omega)))
  · exact Or.inr (Or.inr ⟨i, by rw [show nextV i = j from Fin.ext ((wrap i).symm.trans h)]⟩)

theorem empty : F m ∅ = V m := by ext; simp [F,face,V]

theorem incidence : Incidence (D m) (E m) := by
  intro S
  constructor
  · rintro ⟨u,hu,hz⟩
    apply (clique S).mpr
    intro i hi j hj ne
    apply (pair i j).mpr
    exact Or.inr ((allPolygons ℂ m).noOtherPairs ((system u).mp hu) (i := i.val) (j := j.val) (by omega) (by omega)
      (ne ∘ Fin.ext) (by rw [extAt]; exact hz i hi) (by rw [extAt]; exact hz j hj))
  · intro h
    change (F m S).Nonempty
    rcases casesD h with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [empty]; exact ⟨_,(onLine (m := m) 0 0).1⟩
    · exact ⟨_,onLine i 0⟩
    · rw [edge]; exact Set.singleton_nonempty _
end Cycles
