module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace Lam
open MvPolynomial
variable {n : ℕ}

/-! Lam, arXiv:2405.17332v2, §2.1 pp.17–18, Definition 2.1.
Quotation fragments below identify the source conditions. Indices start at zero. -/
abbrev Faces (n : ℕ) := Finset (Fin n) → Prop
abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Powers (n : ℕ) := Fin n → Fin n → ℕ

/-- “flag simplicial complex” including all singletons and the empty face. -/
def Flag (D : Faces n) : Prop :=
  D ∅ ∧ (∀ S T, D S → T ⊆ S → D T) ∧ (∀ i, D {i}) ∧
  ∀ S, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D {i,j}) → D S

/-- “largest face” size, i.e. dimension plus one. -/
def Rank (D : Faces n) (r : ℕ) : Prop :=
  (∀ S, D S → S.card ≤ r) ∧ ∃ S, D S ∧ S.card = r

/-- “integers” aᵢⱼ > 0 exactly off compatibility, zero padding elsewhere. -/
def Support (D : Faces n) (a : Powers n) : Prop :=
  ∀ i j, a i j = 0 ↔ D {i,j}

/-- “cut out by n equations” (2.1). Zero powers contribute one. -/
def locus (a : Powers n) : Set (Point n) :=
  {u | ∀ i, u i + ∏ j, u j ^ a i j = 1}

/-- “subvariety” obtained by intersection with H_S, with no other restrictions. -/
def face (a : Powers n) (S : Finset (Fin n)) : Set (Point n) :=
  {u | u ∈ locus a ∧ ∀ i ∈ S, u i = 0}

/-- “irreducible” in affine algebraic terms over the complex numbers. -/
def Irred (V : Set (Point n)) : Prop := (vanishingIdeal ℂ V).IsPrime

/-- “dimension” via Krull dimension of the reduced affine coordinate ring. -/
def Dim (V : Set (Point n)) (d : ℕ) : Prop :=
  ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ V) = d

/-- “non-empty exactly when” S is a face. Includes S = ∅. -/
def Incidence (D : Faces n) (a : Powers n) : Prop :=
  ∀ S, (face a S).Nonempty ↔ D S

/-- “pure of codimension” |S|. Irreducibility gives one component,
so purity requires precisely this dimension on that component. -/
def Sections (D : Faces n) (a : Powers n) (r : ℕ) : Prop :=
  ∀ S, D S → Irred (face a S) ∧ S.card ≤ r ∧ Dim (face a S) (r - S.card)

/-- “binary geometry” in Definition 2.1, represented by its defining data. -/
def Binary (D : Faces n) (a : Powers n) : Prop :=
  Flag D ∧ Support D a ∧ Incidence D a ∧
    ∃ r, Rank D r ∧ Dim (locus a) r ∧ Sections D a r

/-- “face complex” of the boundary cycle, §2.3 pp.20–21. -/
def polygon (n : ℕ) : Faces n := fun S =>
  S.card ≤ 1 ∨ ∃ i j : Fin n, S = {i,j} ∧ (i.val + 1) % n = j.val

/-- Conjecture 2.14, p.21. -/
def Conjecture214 : Prop := ∀ n : ℕ, 3 ≤ n →
  ((∃ a : Powers n, Binary (polygon n) a) ↔ n ∈ ([4,5,6,8] : List ℕ))
end Lam
