module
public import AllPoints
public import LamDimension

@[expose] public section
noncomputable section
namespace Cycles
open Lam MvPolynomial
open Polygon hiding X
variable {m : ℕ}
abbrev R (m : ℕ) := MvPolynomial (Fin (m+4)) ℂ
abbrev P := Polynomial ℂ
abbrev φ (i : Fin (m+4)) : R m →ₐ[ℂ] P := aeval (line i Polynomial.X)

theorem lineKer (i : Fin (m+4)) :
    vanishingIdeal ℂ (F m {i}) = RingHom.ker (φ i) := by
  have cmp (t : ℂ) : (Polynomial.aeval t).comp (φ i) = aeval (line i t) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [φ, AlgHom.comp_apply, aeval_X, line, linePoint]
    split_ifs <;> simp
  rw [singleton]
  ext p
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply Polynomial.funext
    intro t
    have e := h _ ⟨t,rfl⟩
    rw [← cmp, AlgHom.comp_apply] at e
    simpa using e
  · rintro h _ ⟨t,rfl⟩
    rw [← cmp, AlgHom.comp_apply,h,map_zero]

theorem onto (i : Fin (m+4)) : Function.Surjective (φ i) := by
  have hx : φ i (X (nextV i)) = Polynomial.X := by
    have ne : (nextV i).val ≠ i.val := distinct i
    simp [φ,line,linePoint,ne]
  intro p
  induction p using Polynomial.induction_on with
  | C a => exact ⟨C a, by simp [φ]⟩
  | add p q hp hq =>
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    exact ⟨x+y,map_add _ _ _⟩
  | monomial n a ih =>
    obtain ⟨x,hx'⟩ := ih
    exact ⟨x * X (nextV i), by rw [map_mul,hx,hx',pow_succ,mul_assoc]⟩

theorem curve (i : Fin (m+4)) : Irred (F m {i}) ∧ Dim (F m {i}) 1 := by
  unfold Irred Dim
  rw [lineKer]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  change ringKrullDim (R m ⧸ RingHom.ker (φ i).toRingHom) = ↑(1:ℕ)
  rw [ringKrullDim_eq_of_ringEquiv ((φ i).toRingHom.quotientKerEquivOfSurjective (onto i))]
  simp [P,Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]

theorem pt (x : Point (m+4)) : Irred {x} ∧ Dim {x} 0 := by
  let f : R m →+* ℂ := (aeval x).toRingHom
  have h : vanishingIdeal ℂ {x} = RingHom.ker f := by
    ext p
    exact mem_vanishingIdeal_singleton_iff x p
  have hf : Function.Surjective f := fun a => ⟨C a, by simp [f]⟩
  unfold Irred Dim
  rw [h]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (f.quotientKerEquivOfSurjective hf)]
  exact ringKrullDim_eq_zero_of_field ℂ

theorem surface : Dim (V m) 2 := by
  unfold Dim
  rw [van]
  let I := ideal ℂ m
  have prime : I.IsPrime := by rw [show I = _ from (van (m := m)).symm]; exact primeV
  have dom : IsDomain (R m ⧸ I) := by infer_instance
  apply le_antisymm
  · obtain ⟨f,hf,hc,hq⟩ := (allPolygons ℂ m).parameters
    let g : Polynomial P →ₐ[ℂ] (R m ⧸ I) :=
      { f with commutes' := fun c => hc c }
    exact upper (two g hf hq)
  · have le : I ≤ RingHom.ker (φ (m := m) 0) := by
      change ideal ℂ m ≤ _
      rw [← lineKer,← van]
      exact vanishingIdeal_anti_mono fun _ h => h.1
    let f := Ideal.Quotient.lift I (φ (m := m) 0).toRingHom (fun _ h => le h)
    have hf : Function.Surjective f :=
      Ideal.Quotient.lift_surjective_of_surjective I _ (onto (m := m) 0)
    have hn : Ideal.Quotient.mk I (X 0) ≠ 0 := by
      rw [Ne,Ideal.Quotient.eq_zero_iff_mem]
      change X (0 : Fin (m+4)) ∉ ideal ℂ m
      rw [← van,mem_vanishingIdeal_iff]
      intro h
      have hh := h _ (onLine (m := m) 1 0).1
      simp [line,linePoint,nextV,prevV] at hh
    have hz : f (Ideal.Quotient.mk I (X 0)) = 0 := by
      change φ (m := m) 0 (X 0) = 0
      simp [φ,line,linePoint]
    have h := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero hn) hz
    simpa [P, Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
      one_add_one_eq_two] using h

theorem sections : Sections (D m) (E m) 2 := by
  intro S hs
  change Irred (F m S) ∧ S.card ≤ 2 ∧ Dim (F m S) (2 - S.card)
  have le := (rank (m := m)).1 S hs
  refine ⟨?_,le,?_⟩
  · rcases casesD hs with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [empty]; exact primeV
    · exact (curve i).1
    · rw [edge]; exact (pt _).1
  · rcases casesD hs with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [empty]; exact surface
    · rw [Finset.card_singleton]; exact (curve i).2
    · have ne : i ≠ nextV i := fun e => distinct i (congrArg Fin.val e.symm)
      rw [edge,Finset.card_pair_eq_two_iff.mpr ne]
      exact (pt _).2

theorem binary : Binary (polygon (m+4)) (E m) :=
  ⟨flag,support,incidence,2,rank,surface,sections⟩

end Cycles
