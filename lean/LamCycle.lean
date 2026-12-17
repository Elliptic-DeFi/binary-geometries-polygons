module
public import LamDefinition
public import Certificate

@[expose] public section
noncomputable section
namespace Seven
open Lam Polygon MvPolynomial

abbrev D := polygon 7
def E : Powers 7 := fun i j => power 3 i.val j.val
abbrev V := locus E
abbrev F := face E
theorem cert : Certificate ℂ 3 := allPolygons ℂ 3

def nextV (i : Fin 7) : Fin 7 := ⟨(i.val+1)%7, by omega⟩
def prevV (i : Fin 7) : Fin 7 := ⟨(i.val+6)%7, by omega⟩

theorem around (i : Fin 7) : Around 3 i.val (nextV i).val (prevV i).val := by
  constructor <;> (try simp only [nextV, prevV, adj]) <;> omega

theorem pair (i j : Fin 7) : D {i,j} ↔ i = j ∨ adj 3 i.val j.val := by
  constructor
  · rintro (h|⟨a,b,h,hb⟩)
    · exact Or.inl (Finset.card_le_one.mp h i (by simp) j (by simp))
    · have h₁ : i = a ∨ i = b := by
        have : i ∈ ({a,b} : Finset (Fin 7)) := h ▸ (by simp : i ∈ ({i,j} : Finset (Fin 7)))
        simpa using this
      have h₂ : j = a ∨ j = b := by
        have : j ∈ ({a,b} : Finset (Fin 7)) := h ▸ (by simp : j ∈ ({i,j} : Finset (Fin 7)))
        simpa using this
      unfold adj
      omega
  · rintro (rfl|h)
    · left; simp
    · right
      unfold adj at h
      by_cases e : (i.val+1)%7 = j.val
      · exact ⟨i,j,rfl,e⟩
      · exact ⟨j,i,by ext; simp [or_comm],by omega⟩

theorem clique (S : Finset (Fin 7)) :
    D S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D {i,j} := by
  constructor
  · rintro (h|⟨a,b,rfl,h⟩) i hi j hj ne
    · exact (ne (Finset.card_le_one.mp h i hi j hj)).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rw [pair]; unfold adj; omega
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

theorem flag : Flag D :=
  ⟨Or.inl (by simp), fun S T hs sub => (clique T).mpr fun i hi j hj =>
    (clique S).mp hs i (sub hi) j (sub hj), fun _ => Or.inl (by simp),
    fun S => (clique S).mpr⟩

theorem rank : Rank D 2 := by
  constructor
  · rintro S (h|⟨i,j,rfl,_⟩)
    · omega
    · have := Finset.card_pair_eq_one_or_two (a := i) (b := j)
      omega
  · exact ⟨{0,1}, Or.inr ⟨0,1,rfl,rfl⟩, by decide⟩

theorem support : Support D E := by
  intro i j
  rw [pair]
  simpa only [E, Fin.ext_iff] using cert.support i.val j.val

end Seven
