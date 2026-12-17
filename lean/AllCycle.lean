module
public import LamDefinition
public import Certificate

@[expose] public section
noncomputable section
namespace Cycles
open Lam Polygon MvPolynomial

variable (m : ℕ)
abbrev D := polygon (m+4)
def E : Powers (m+4) := fun i j => power m i.val j.val
abbrev V := locus (E m)
abbrev F := face (E m)

variable {m}
def nextV (i : Fin (m+4)) : Fin (m+4) :=
  ⟨if i.val = m+3 then 0 else i.val+1, by split <;> omega⟩
def prevV (i : Fin (m+4)) : Fin (m+4) :=
  ⟨if i.val = 0 then m+3 else i.val-1, by split <;> omega⟩

theorem wrap (i : Fin (m+4)) : (i.val+1) % (m+4) = (nextV i).val := by
  simp only [nextV]
  split
  · rw [show i.val+1 = m+4 by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem around (i : Fin (m+4)) : Around m i.val (nextV i).val (prevV i).val := by
  have h := neighbors (m := m) (i := i.val) (by omega)
  exact ⟨h.hi,h.hb,h.ha,h.ib,h.ia,h.ne.symm⟩

theorem distinct (i : Fin (m+4)) : (nextV i).val ≠ i.val := by
  simp only [nextV]
  split <;> omega

theorem pair (i j : Fin (m+4)) : D m {i,j} ↔ i = j ∨ adj m i.val j.val := by
  constructor
  · rintro (h|⟨a,b,h,hb⟩)
    · exact Or.inl (Finset.card_le_one.mp h i (by simp) j (by simp))
    · have h₁ : i = a ∨ i = b := by
        have : i ∈ ({a,b} : Finset (Fin (m+4))) := h ▸ (by simp : i ∈ ({i,j} : Finset (Fin (m+4))))
        simpa using this
      have h₂ : j = a ∨ j = b := by
        have : j ∈ ({a,b} : Finset (Fin (m+4))) := h ▸ (by simp : j ∈ ({i,j} : Finset (Fin (m+4))))
        simpa using this
      rw [wrap] at hb
      simp only [nextV] at hb
      unfold adj
      split at hb <;> omega
  · rintro (rfl|h)
    · left; simp
    · right
      unfold adj at h
      by_cases e : (nextV i).val = j.val
      · exact ⟨i,j,rfl,(wrap i).trans e⟩
      · refine ⟨j,i,by ext; simp [or_comm],?_⟩
        rw [wrap]
        simp only [nextV] at e ⊢
        split at e <;> split <;> omega

theorem clique (S : Finset (Fin (m+4))) :
    D m S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D m {i,j} := by
  constructor
  · rintro (h|⟨a,b,rfl,h⟩) i hi j hj ne
    · exact (ne (Finset.card_le_one.mp h i hi j hj)).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rw [wrap] at h
      simp only [nextV] at h
      rw [pair]; unfold adj; split at h <;> omega
  · intro h
    by_cases small : S.card ≤ 1
    · exact Or.inl small
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
    have edge := h i hi j hj ne
    have hij := (pair i j).mp edge
    suffices S = {i,j} by rwa [this]
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra bad
      have a := (pair i k).mp (h i hi k hk (by omega))
      have b := (pair j k).mp (h j hj k hk (by omega))
      unfold adj at a b hij
      omega
    · rintro (rfl|rfl) <;> assumption

theorem flag : Flag (D m) :=
  ⟨Or.inl (by simp), fun S T hs sub => (clique T).mpr fun i hi j hj =>
    (clique S).mp hs i (sub hi) j (sub hj), fun _ => Or.inl (by simp),
    fun S => (clique S).mpr⟩

theorem rank : Rank (D m) 2 := by
  constructor
  · rintro S (h|⟨i,j,rfl,_⟩)
    · omega
    · have := Finset.card_pair_eq_one_or_two (a := i) (b := j)
      omega
  · let i : Fin (m+4) := 0
    exact ⟨{i,nextV i}, Or.inr ⟨i,nextV i,rfl,wrap i⟩,
      Finset.card_pair_eq_two_iff.mpr (fun e => distinct i (congrArg Fin.val e.symm))⟩

theorem support : Support (D m) (E m) := by
  intro i j
  rw [pair]
  simpa only [E, Fin.ext_iff] using (allPolygons ℂ m).support i.val j.val

end Cycles
