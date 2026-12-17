module
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Integral
@[expose] public section
noncomputable section
namespace Lam
open Algebra
variable {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]

theorem upper [Algebra.FiniteType K A] (h : trdeg K A = 2) :
    ringKrullDim A ≤ 2 := by
  obtain ⟨n,g,hg,gi⟩ := exists_integral_inj_algHom_of_fg K A
  let B := MvPolynomial (Fin n) K
  have hle := trdeg_le_of_injective g hg
  rw [h, MvPolynomial.trdeg_of_isDomain] at hle
  have hn : n ≤ 2 := by simpa using hle
  let : Algebra B A := g.toAlgebra
  have : Algebra.IsIntegral B A := ⟨gi⟩
  have le : ringKrullDim A ≤ ringKrullDim B :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A))
      (fun p q hpq => Ideal.IsIntegral.under_lt_under (R := B) (I := p.asIdeal) (J := q.asIdeal) hpq)
  apply le.trans
  unfold B
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  rw [zero_add, Nat.card_fin]
  exact_mod_cast hn

theorem two (g : Polynomial (Polynomial K) →ₐ[K] A) (inj : Function.Injective g)
    (frac : ∀ a, ∃ p q, q ≠ 0 ∧ g q * a = g p) : trdeg K A = 2 := by
  let B := Polynomial (Polynomial K)
  let : Algebra B A := g.toAlgebra
  have : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr inj
  have : Algebra.IsAlgebraic B A := by
    constructor
    intro a
    obtain ⟨p,q,hq,eq⟩ := frac a
    apply IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero hq)
    rw [Algebra.smul_def]
    change IsAlgebraic B (g q * a)
    rw [eq]
    exact isAlgebraic_algebraMap p
  rw [← trdeg_add_eq K B (A := A), trdeg_eq_zero (R := B) (A := A), add_zero]
  unfold B
  rw [← trdeg_add_eq K (Polynomial K) (A := Polynomial (Polynomial K)),
    Polynomial.trdeg_of_isDomain, Polynomial.trdeg_of_isDomain]
  exact one_add_one_eq_two
end Lam
