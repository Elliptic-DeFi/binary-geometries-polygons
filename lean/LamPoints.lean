module
public import LamCycle
@[expose] public section
noncomputable section
namespace Seven
open Lam Polygon MvPolynomial

def extend (u : Point 7) (i : ℕ) : ℂ := if h : i < 7 then u ⟨i,h⟩ else 0
@[simp] theorem extAt (u : Point 7) (i : Fin 7) : extend u i.val = u i := by
  simp [extend]

theorem system (u : Point 7) : u ∈ V ↔ System 3 (extend u) := by
  have eq (i : Fin 7) : mon 3 (extend u) (power 3 i.val) = ∏ j, u j ^ E i j := by
    unfold mon
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by simp [E]
  constructor
  · intro h i hi
    let j : Fin 7 := ⟨i,by omega⟩
    change extend u j.val + mon 3 (extend u) (power 3 j.val) = 1
    rw [eq,extAt]; exact h j
  · intro h i
    have hi := h i.val (by omega)
    rwa [eq,extAt] at hi

theorem zeros : V = zeroLocus ℂ (equations ℂ 3 0 6) := by
  ext u
  rw [system, equations, zeroLocus_span]
  have ev (i : ℕ) : aeval u (varAt ℂ 3 i) = extend u i := by
    unfold varAt extend
    split <;> simp_all
  have eq (i : ℕ) :
      aeval u (varAt ℂ 3 i + mon 3 (varAt ℂ 3) (power 3 i) - 1) = 0 ↔
      extend u i + mon 3 (extend u) (power 3 i) = 1 := by
    simp only [mon,map_sub,map_one,map_add,map_prod,map_pow,ev,sub_eq_zero]
  constructor
  · rintro h p ⟨i,_,hi,rfl⟩
    exact (eq i).mpr (h i hi)
  · intro h i hi
    exact (eq i).mp (h _ ⟨i,Nat.zero_le _,hi,rfl⟩)

theorem van : vanishingIdeal ℂ V = ideal ℂ 3 := by
  have := cert.prime
  rw [zeros, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  exact cert.identification

theorem primeV : Irred V := by
  unfold Irred
  rw [van, ← cert.identification]
  exact cert.prime

def line {R : Type} [CommRing R] (i : Fin 7) (t : R) (j : Fin 7) :=
  linePoint i.val (nextV i).val (prevV i).val t j.val

theorem onLine (i : Fin 7) (t : ℂ) : line i t ∈ F {i} := by
  have h := (cert.lines (around i) (extend (line i t))).mpr (by
    refine ⟨t, ?_, ?_⟩
    · intro j hj
      exact extAt (line i t) ⟨j,by omega⟩
    · intro y hy
      have e := hy _ (around i).ha
      have ne : (nextV i).val ≠ i.val := by simp only [nextV]; omega
      rw [extAt] at e
      simpa [line,linePoint,ne] using e.symm)
  exact ⟨(system _).mpr h.1, by simpa using h.2⟩

theorem singleton (i : Fin 7) : F {i} = Set.range (line (R := ℂ) i) := by
  ext u
  constructor
  · rintro ⟨hu,hz⟩
    obtain ⟨t,ht,_⟩ := (cert.lines (around i) (extend u)).mp
      ⟨(system u).mp hu, by rw [extAt]; exact hz i (by simp)⟩
    exact ⟨t,funext fun j => (ht j.val (by omega)).symm.trans (extAt u j)⟩
  · rintro ⟨t,rfl⟩
    exact onLine i t

theorem edge (i : Fin 7) : F {i,nextV i} = {line i (0:ℂ)} := by
  ext u
  constructor
  · rintro ⟨hu,hz⟩
    have hi : u ∈ F {i} := ⟨hu, by simpa using hz i (by simp)⟩
    rw [singleton] at hi
    obtain ⟨t,rfl⟩ := hi
    have ne : (nextV i).val ≠ i.val := by simp only [nextV]; omega
    have ht : t = 0 := by simpa [line,linePoint,ne] using hz (nextV i) (by simp)
    rw [ht]; rfl
  · rintro (rfl : u = _)
    exact ⟨(onLine i 0).1, by simp [line,linePoint]⟩

theorem casesD {S : Finset (Fin 7)} (h : D S) :
    S = ∅ ∨ (∃ i, S = {i}) ∨ ∃ i, S = {i,nextV i} := by
  rcases h with h|⟨i,j,rfl,h⟩
  · by_cases e : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp e)
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp (by omega)))
  · exact Or.inr (Or.inr ⟨i, by rw [show nextV i = j from Fin.ext h]⟩)

theorem empty : F ∅ = V := by ext; simp [F,face,V]

theorem incidence : Incidence D E := by
  intro S
  constructor
  · rintro ⟨u,hu,hz⟩
    apply (clique S).mpr
    intro i hi j hj ne
    apply (pair i j).mpr
    exact Or.inr (cert.noOtherPairs ((system u).mp hu) (i := i.val) (j := j.val) (by omega) (by omega)
      (ne ∘ Fin.ext) (by rw [extAt]; exact hz i hi) (by rw [extAt]; exact hz j hj))
  · intro h
    change (F S).Nonempty
    rcases casesD h with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [empty]; exact ⟨_,(onLine 0 0).1⟩
    · exact ⟨_,onLine i 0⟩
    · rw [edge]; exact Set.singleton_nonempty _
end Seven
