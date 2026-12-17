module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# The heptagon counterexample to Lam's Conjecture 2.14: statement

Statement audited by Palomar's Comparator. This file imports only Mathlib. It repeats the
definitions of `LamDefinition.lean` (Lam's Definition 2.1 and Conjecture 2.14, arXiv:2405.17332v2,
pages 17–21) and the exponent function `Polygon.power` of `Polygons.lean`, and states

  `Lam.heptagon_counterexample`: the seven equations `u i + ∏ j, u j ^ power 3 i j = 1` cut out
  a binary geometry for the face complex of the heptagon, and Conjecture 2.14 is false.

Scope. The statement is about complex points of the affine zero set. Irreducibility is primality
of the vanishing ideal, dimension is Krull dimension of the coordinate ring, and pure codimension
of an irreducible section is a dimension count. Smoothness, scheme-theoretic generation and the
positive real locus are not part of Definition 2.1 and are not part of this statement.

Conventions. Lam's vertex set `[n] = {1, …, n}` is `Fin n = {0, …, n-1}`. A complex is a
predicate on finite subsets of `Fin n`. The exponents are a full `n × n` matrix of natural
numbers in which the entries on compatible pairs are zero.
-/

noncomputable section
namespace Polygon

/-- Exponent of `u j` in the equation of vertex `i` of the polygon with `m + 4` vertices: zero
on the diagonal and on cyclically adjacent pairs, one if either vertex is `0` or `1`, and
otherwise the distance minus one. -/
def power (m i j : ℕ) : ℕ :=
  if i=j ∨ i+1=j ∨ j+1=i ∨ (i=0 ∧ j=m+3) ∨ (j=0 ∧ i=m+3)
  then 0 else if i<2 ∨ j<2 then 1 else (i-j)+(j-i)-1

end Polygon

namespace Lam
open MvPolynomial
variable {n : ℕ}

/-- A collection of subsets of the vertex set `Fin n`. -/
abbrev Faces (n : ℕ) := Finset (Fin n) → Prop
/-- A point of `ℂⁿ`. -/
abbrev Point (n : ℕ) := Fin n → ℂ
/-- The exponents `a i j` of equation (2.1). -/
abbrev Powers (n : ℕ) := Fin n → Fin n → ℕ

/-- "A simplicial complex ∆ on [n] is a collection of subsets ∆ ⊆ 2^[n] satisfying: (1) If
F ∈ ∆ and F′ ⊂ F then F′ ∈ ∆. (2) ∆ is non-empty." "We say that ∆ is a flag complex if each
{i} is a face of ∆ for each i, and for r > 2, we have that F = {a₁, …, a_r} ∈ ∆ whenever
{a_i, a_j} ∈ ∆ for all 1 ≤ i < j ≤ r."

A non-empty collection closed under subsets contains `∅`, which is the first clause. The last
clause is stated for every `S`; for `S` with at most two elements it follows from the others. -/
def Flag (D : Faces n) : Prop :=
  D ∅ ∧ (∀ S T, D S → T ⊆ S → D T) ∧ (∀ i, D {i}) ∧
  ∀ S, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D {i,j}) → D S

/-- "The dimension dim ∆ is the size of the largest face in ∆, minus one."

`Rank D r` says the largest face has `r` elements, so `dim ∆ = r - 1`. -/
def Rank (D : Faces n) (r : ℕ) : Prop :=
  (∀ S, D S → S.card ≤ r) ∧ ∃ S, D S ∧ S.card = r

/-- "We write i ∼ j if {i, j} is a face of a flag complex ∆, and say that i and j are
compatible. Otherwise, i and j are incompatible." Equation (2.1) is stated "for integers
a_ij > 0" on incompatible pairs.

The exponent is positive exactly on incompatible pairs and zero on compatible pairs. A vertex
is compatible with itself, since `{i,i} = {i}` is a face. -/
def Support (D : Faces n) (a : Powers n) : Prop :=
  ∀ i j, a i j = 0 ↔ D {i,j}

/-- "an affine algebraic variety Ũ ⊂ ℂⁿ … cut out by n equations of the form
(2.1) R_i := u_i + ∏_{j | j ≁ i} u_j^{a_ij} − 1 = 0, i = 1, 2, …, n".

The set of complex points satisfying all `n` equations. Zero exponents contribute a factor
one, so under `Support` the product is over the incompatible `j`. -/
def locus (a : Powers n) : Set (Point n) :=
  {u | ∀ i, u i + ∏ j, u j ^ a i j = 1}

/-- "For S ⊂ [n], let H_S ⊂ ℂ^[n] denote the subspace where x_s = 0 for s ∈ S." "the
subvariety Ũ_S := Ũ ∩ H_S".

The closed section: coordinates outside `S` are unrestricted and may also vanish. -/
def face (a : Powers n) (S : Finset (Fin n)) : Set (Point n) :=
  {u | u ∈ locus a ∧ ∀ i ∈ S, u i = 0}

/-- "Ũ_S is irreducible".

A non-empty Zariski-closed subset of `ℂⁿ` is irreducible exactly when its vanishing ideal is
prime. -/
def Irred (V : Set (Point n)) : Prop := (vanishingIdeal ℂ V).IsPrime

/-- "of dimension dim Ũ = dim ∆ + 1".

The dimension of a Zariski-closed subset of `ℂⁿ` is the Krull dimension of its coordinate
ring, the polynomial ring modulo the vanishing ideal. -/
def Dim (V : Set (Point n)) (d : ℕ) : Prop :=
  ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ V) = d

/-- "for a subset S ⊂ [n], the subvariety Ũ_S := Ũ ∩ H_S is non-empty exactly when S ∈ ∆".

Quantified over every subset `S`, including `S = ∅`. -/
def Incidence (D : Faces n) (a : Powers n) : Prop :=
  ∀ S, (face a S).Nonempty ↔ D S

/-- "and in this case Ũ_S is irreducible, and pure of codimension |S| in Ũ."

Here `r` is the dimension of `Ũ`. An irreducible section has a single component, so it is
pure of codimension `|S|` exactly when its dimension is `r - |S|`. The case `S = ∅` requires
`Ũ` itself to be irreducible. -/
def Sections (D : Faces n) (a : Powers n) (r : ℕ) : Prop :=
  ∀ S, D S → Irred (face a S) ∧ S.card ≤ r ∧ Dim (face a S) (r - S.card)

/-- Definition 2.1: "Let ∆ be a flag simplicial complex on [n]. A binary geometry Ũ for ∆ is
an affine algebraic variety Ũ ⊂ ℂⁿ of dimension dim Ũ = dim ∆ + 1 cut out by n equations of
the form (2.1) … for integers a_ij > 0, satisfying the following property: for a subset
S ⊂ [n], the subvariety Ũ_S := Ũ ∩ H_S is non-empty exactly when S ∈ ∆, and in this case Ũ_S
is irreducible, and pure of codimension |S| in Ũ."

`Binary D a` says that the equations with exponents `a` cut out a binary geometry for `D`. -/
def Binary (D : Faces n) (a : Powers n) : Prop :=
  Flag D ∧ Support D a ∧ Incidence D a ∧
    ∃ r, Rank D r ∧ Dim (locus a) r ∧ Sections D a r

/-- "Now let ∆ be a 1-dimensional flag simplicial complex with vertex set [n] that is a
pseudomanifold. Then ∆ can be viewed as a graph, and as a graph it is a disjoint union of
cycles. If we further assume that this graph is connected, then ∆ is the face complex of the
n-gon."

The cycle on `n` vertices: the empty set, the vertices, and the pairs `{i, i+1}` modulo `n`. -/
def polygon (n : ℕ) : Faces n := fun S =>
  S.card ≤ 1 ∨ ∃ i j : Fin n, S = {i,j} ∧ (i.val + 1) % n = j.val

/-- Conjecture 2.14: "Let ∆ be the face complex of a n-gon. Then a binary geometry for ∆
exists if and only if n ∈ {4, 5, 6, 8}."

Stated for `n ≥ 3`. -/
def Conjecture214 : Prop := ∀ n : ℕ, 3 ≤ n →
  ((∃ a : Powers n, Binary (polygon n) a) ↔ n ∈ ([4,5,6,8] : List ℕ))

/-- The heptagon equations give a binary geometry for the face complex of the heptagon, so
Conjecture 2.14 fails at `n = 7`. -/
theorem heptagon_counterexample :
    Binary (polygon 7) (fun i j => Polygon.power 3 i.val j.val) ∧ ¬ Conjecture214 := by
  sorry
end Lam
