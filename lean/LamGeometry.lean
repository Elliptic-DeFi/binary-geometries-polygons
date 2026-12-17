module
public import LamPoints
public import LamDimension

@[expose] public section
noncomputable section
namespace Seven
open Lam MvPolynomial
open Polygon hiding X
abbrev R := MvPolynomial (Fin 7) ℂ
abbrev P := Polynomial ℂ
abbrev φ (i : Fin 7) : R →ₐ[ℂ] P := aeval (line i Polynomial.X)

theorem lineKer (i : Fin 7) :
    vanishingIdeal ℂ (F {i}) = RingHom.ker (φ i) := by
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

theorem onto (i : Fin 7) : Function.Surjective (φ i) := by
  have hx : φ i (X (nextV i)) = Polynomial.X := by
    have ne : (nextV i).val ≠ i.val := by simp only [nextV]; omega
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

theorem curve (i : Fin 7) : Irred (F {i}) ∧ Dim (F {i}) 1 := by
  unfold Irred Dim
  rw [lineKer]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  change ringKrullDim (R ⧸ RingHom.ker (φ i).toRingHom) = ↑(1:ℕ)
  rw [ringKrullDim_eq_of_ringEquiv ((φ i).toRingHom.quotientKerEquivOfSurjective (onto i))]
  simp [P,Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]

theorem pt (x : Point 7) : Irred {x} ∧ Dim {x} 0 := by
  let f : R →+* ℂ := (aeval x).toRingHom
  have h : vanishingIdeal ℂ {x} = RingHom.ker f := by
    ext p
    exact mem_vanishingIdeal_singleton_iff x p
  have hf : Function.Surjective f := fun a => ⟨C a, by simp [f]⟩
  unfold Irred Dim
  rw [h]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (f.quotientKerEquivOfSurjective hf)]
  exact ringKrullDim_eq_zero_of_field ℂ

theorem surface : Dim V 2 := by
  unfold Dim
  rw [van]
  let I := ideal ℂ 3
  have prime : I.IsPrime := by rw [show I = _ from van.symm]; exact primeV
  have dom : IsDomain (R ⧸ I) := by infer_instance
  apply le_antisymm
  · obtain ⟨f,hf,hc,hq⟩ := cert.parameters
    let g : Polynomial P →ₐ[ℂ] (R ⧸ I) :=
      { f with commutes' := fun c => hc c }
    exact upper (two g hf hq)
  · have le : I ≤ RingHom.ker (φ 0) := by
      change ideal ℂ 3 ≤ _
      rw [← lineKer,← van]
      exact vanishingIdeal_anti_mono fun _ h => h.1
    let f := Ideal.Quotient.lift I (φ 0).toRingHom (fun _ h => le h)
    have hf : Function.Surjective f :=
      Ideal.Quotient.lift_surjective_of_surjective I _ (onto 0)
    have hn : Ideal.Quotient.mk I (X 0) ≠ 0 := by
      rw [Ne,Ideal.Quotient.eq_zero_iff_mem]
      change X (0 : Fin 7) ∉ ideal ℂ 3
      rw [← van,mem_vanishingIdeal_iff]
      intro h
      have hh := h _ (onLine 1 0).1
      simp [line,linePoint,nextV,prevV] at hh
    have hz : f (Ideal.Quotient.mk I (X 0)) = 0 := by
      change φ 0 (X 0) = 0
      simp [φ,line,linePoint]
    have h := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero hn) hz
    simpa [P, Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
      one_add_one_eq_two] using h

theorem sections : Sections D E 2 := by
  intro S hs
  change Irred (F S) ∧ S.card ≤ 2 ∧ Dim (F S) (2 - S.card)
  have le := rank.1 S hs
  refine ⟨?_,le,?_⟩
  · rcases casesD hs with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [empty]; exact primeV
    · exact (curve i).1
    · rw [edge]; exact (pt _).1
  · rcases casesD hs with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [empty]; exact surface
    · rw [Finset.card_singleton]; exact (curve i).2
    · have ne : i ≠ nextV i := by intro e; have h := congrArg Fin.val e; simp only [nextV] at h; omega
      rw [edge,Finset.card_pair_eq_two_iff.mpr ne]
      exact (pt _).2

theorem binary : Binary (polygon 7) E :=
  ⟨flag,support,incidence,2,rank,surface,sections⟩

theorem counterexample : ¬ Conjecture214 := by
  intro h
  have bad := (h 7 (by decide)).mp ⟨E,binary⟩
  simp at bad
end Seven
