module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-!
Binary geometries for polygons. Algebraic verification supplement.
Patrick S J Loughran. AI assistance is described in README.md.
Read Polygon.power, Polygon.System, Polygon.equations and Polygon.TwoParameters
for the exact statements. Throughout, the polygon has m + 4 vertices.
-/

/-! ## Polygon -/
/-!
The cyclic labels are 0,...,m+3, so n=m+4. Prefixes and suffixes use
the cuts after vertices 2,...,m+2. The Lean cut i is cut i+1 in the paper.
-/
namespace Polygon
variable {R : Type*} [CommRing R] {m : ℕ}

def A (u : ℕ → R) (i : ℕ) := ∏ j ∈ Finset.range (i+1), u (j+2)
def B (m : ℕ) (u : ℕ → R) (i : ℕ) :=
  ∏ j ∈ Finset.range (m+1-i), u (m+3-j)
def P (u : ℕ → R) (i : ℕ) := u 1 * ∏ k ∈ Finset.range i, A u k
def Q (m : ℕ) (u : ℕ → R) (i : ℕ) :=
  u 0 * ∏ k ∈ Finset.range (m-i), B m u (m-k)
def L (m : ℕ) (u : ℕ → R) := A u 0 * B m u 0

variable (u : ℕ → R)
@[simp] theorem A_zero : A u 0 = u 2 := by simp [A]
@[simp] theorem B_end : B m u m = u (m+3) := by
  unfold B
  rw [show m+1-m=1 by omega]
  simp
@[simp] theorem P_zero : P u 0 = u 1 := by simp [P]
@[simp] theorem Q_end : Q m u m = u 0 := by simp [Q]
theorem nextA (i) : A u (i+1) = A u i * u (i+3) := by
  unfold A
  rw [Finset.prod_range_succ]
theorem prevB {i} (h : i < m) : B m u i = u (i+3) * B m u (i+1) := by
  unfold B
  rw [show m+1-i = m+1-(i+1)+1 by omega, Finset.prod_range_succ,
      show m+3-(m+1-(i+1))=i+3 by omega, mul_comm]
theorem nextP (i) : P u (i+1) = P u i * A u i := by
  simp only [P, Finset.prod_range_succ, mul_assoc]
theorem prevQ {i} (h : i < m) : Q m u i = B m u (i+1) * Q m u (i+1) := by
  unfold Q
  rw [show m-i = m-(i+1)+1 by omega, Finset.prod_range_succ,
      show m-(m-(i+1))=i+1 by omega]
  ring
theorem cut {i} (h : i ≤ m) : A u i * B m u i = L m u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega), nextA, prevB u (show i < m by omega), mul_assoc]

/-- Rows 1 to n-2 of the polygon. -/
structure Middle (m : ℕ) (v : ℕ → R) : Prop where
  one : v 1 + B m v 0 = 1
  two : v 2 + Q m v 0 = 1
  inside : ∀ i < m, v (i+3) + P v i * Q m v (i+1) = 1

structure Full (m : ℕ) (v : ℕ → R) : Prop extends Middle m v where
  zero : v 0 + A v m = 1
  last : v (m+3) + P v m = 1

theorem propagate (h : Middle m u) {i} (hi : i ≤ m) :
    1 - A u i = Q m u i ∧ 1 - B m u i = P u i := by
  induction i with
  | zero =>
    rw [A_zero, P_zero]
    exact ⟨sub_eq_iff_eq_add.mpr (by rw [add_comm, h.two]),
      sub_eq_iff_eq_add.mpr h.one.symm⟩
  | succ i ih =>
    have lt : i < m := hi
    obtain ⟨a,b⟩ := ih (by omega)
    have e := h.inside i lt
    have f : u (i+3) = 1-P u i * Q m u (i+1) := eq_sub_of_add_eq e
    have nb : 1 - B m u (i+1) = P u (i+1) := by
      calc
        _ = P u i - P u i * Q m u (i+1) * B m u (i+1) := by
          rw [prevB u lt, f] at b
          conv_rhs => lhs; rw [← b]
          ring
        _ = P u i * (1 - Q m u i) := by rw [prevQ u lt]; ring
        _ = _ := by rw [nextP, ← a, sub_sub_cancel]
    refine ⟨?_, nb⟩
    calc
      _ = Q m u i + P u (i+1) * Q m u (i+1) := by rw [nextA, nextP, ← a, f]; ring
      _ = _ := by rw [prevQ u lt, ← nb]; ring

theorem middle_iff : Middle m u ↔ Full m u := by
  refine ⟨fun h => ⟨h, ?_, ?_⟩, Full.toMiddle⟩
  · have a := (propagate u h (le_refl m)).1
    rw [Q_end] at a
    rw [← a, sub_add_cancel]
  · have b := (propagate u h (le_refl m)).2
    rw [B_end] at b
    rw [← b, add_sub_cancel]
end Polygon

/-! ## Coordinates -/
namespace Polygon
variable {R : Type*} [CommRing R] {m : ℕ}

def Chain (m : ℕ) (l : R) (x : ℕ → R) :=
  ∀ i ≤ m, (1 - x i) * x (i+1) = l * x i

def X (m : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  if i ≤ m then 1 - B m u i else A u m - L m u

def coord (m : ℕ) (l : R) (x : ℕ → R) (j : ℕ) : R :=
  if j = 0 then 1 - (l + x (m+1))
  else if j = 1 then x 0
  else if j = 2 then l + x 1
  else if j = m+3 then 1 - x m
  else 1 - x (j-3) * (1 - (l + x (j-1)))

variable {u : ℕ → R} {l : R} {x : ℕ → R}
theorem successor (h : Middle m u) {i} (hi : i ≤ m) :
    X m u (i+1) = A u i * X m u i := by
  rcases hi.eq_or_lt with rfl|lt
  · simp only [X, ite_eq_right (Nat.not_succ_le_self _), ite_eq_left (le_refl _)]
    rw [← cut u (le_refl i)]
    ring
  · simp only [X, ite_eq_left (show i+1 ≤ m from lt), ite_eq_left (show i ≤ m by omega)]
    rw [(propagate u h lt).2, (propagate u h (show i ≤ m by omega)).2, nextP, mul_comm]

theorem xplus (h : Middle m u) {i} (hi : i ≤ m) :
    L m u + X m u (i+1) = A u i := by
  rw [successor h hi, X, ite_eq_left hi, ← cut u hi]
  ring

theorem toChain (h : Middle m u) : Chain m (L m u) (X m u) := by
  intro i hi
  rw [successor h hi]
  have e : (1-X m u i)*A u i = L m u := by
    rw [X, ite_eq_left hi, sub_sub_cancel, mul_comm, cut u hi]
  rw [← mul_assoc, e]

theorem coordIn {i} (hi : i < m) :
    coord m l x (i+3) = 1 - x i * (1 - (l + x (i+2))) := by
  simp [coord, show i ≠ m by omega]

theorem recoverU (h : Middle m u) {j} (hj : j ≤ m+3) :
    coord m (L m u) (X m u) j = u j := by
  have hf := (middle_iff u).mp h
  match j with
  | 0 => simp [coord, xplus h (le_refl m), eq_sub_of_add_eq hf.zero |>.symm]
  | 1 => simp [coord, X, eq_sub_of_add_eq h.one |>.symm]
  | 2 => simp [coord, xplus h (show 0 ≤ m by omega)]
  | i+3 =>
    by_cases he : i = m
    · subst i
      simp [coord, X]
    · have lt : i < m := by omega
      rw [coordIn lt, xplus h (show i+1 ≤ m from lt), X, ite_eq_left (le_of_lt lt),
          (propagate u h (le_of_lt lt)).2, (propagate u h lt).1]
      exact (eq_sub_of_add_eq (h.inside i lt)).symm

theorem chainMul (h : Chain m l x) {i} (hi : i ≤ m) :
    x i * (l + x (i+1)) = x (i+1) := by
  calc
    _ = x (i+1) + l*x i - (1-x i)*x (i+1) := by ring
    _ = _ := by rw [h i hi, add_sub_cancel_right]

theorem chainPair (h : Chain m l x) {i} (hi : i ≤ m) :
    (l + x (i+1)) * (1-x i) = l := by
  rw [mul_sub, mul_comm _ (x i), chainMul h hi]
  ring

theorem coordA (h : Chain m l x) {i} (hi : i ≤ m) :
    A (coord m l x) i = l + x (i+1) := by
  induction i with
  | zero => simp [coord]
  | succ i ih =>
    have hi' : i ≤ m := by omega
    rw [nextA, ih hi', coordIn (show i < m from hi)]
    calc
      _ = l + x (i+1) - x i * (l + x (i+1)) * (1 - (l + x (i+2))) := by ring
      _ = l + x (i+1) * (l + x (i+2)) := by rw [chainMul h hi']; ring
      _ = _ := by rw [chainMul h hi]

theorem coordB (h : Chain m l x) {i} (hi : i ≤ m) :
    B m (coord m l x) i = 1 - x i := by
  induction hi using Nat.decreasingInduction with
  | self => simp [coord]
  | of_succ i lt ih =>
    rw [prevB _ lt, ih, coordIn lt]
    calc
      _ = (1-x i)*(1-x (i+1)) + x i*((l+x (i+2))*(1-x (i+1))) := by ring
      _ = 1-x i - (1-x i)*x (i+1) + l*x i := by rw [chainPair h lt]; ring
      _ = _ := by rw [h i (le_of_lt lt)]; ring

theorem coordP (h : Chain m l x) {i} (hi : i ≤ m) :
    P (coord m l x) i = x i := by
  induction i with
  | zero => simp [coord]
  | succ i ih =>
    have t : i ≤ m := by omega
    rw [nextP, ih t, coordA h t, chainMul h t]

theorem coordQ (h : Chain m l x) {i} (hi : i ≤ m) :
    Q m (coord m l x) i = 1 - (l + x (i+1)) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [coord]
  | of_succ i lt ih =>
    rw [prevQ _ lt, ih, coordB h lt, mul_sub, mul_comm _ (l + _), chainPair h lt]
    ring

theorem fromChain (h : Chain m l x) : Full m (coord m l x) := by
  apply (middle_iff _).mp
  constructor
  · rw [coordB h (Nat.zero_le m)]
    simp [coord]
  · rw [coordQ h (Nat.zero_le m)]
    simp [coord]
  · intro i lt
    rw [coordP h (le_of_lt lt), coordQ h lt, coordIn lt]
    ring

theorem recoverL (h : Chain m l x) : L m (coord m l x) = l := by
  unfold L
  rw [coordA h (Nat.zero_le m), coordB h (Nat.zero_le m), chainPair h (Nat.zero_le m)]

theorem recoverX (h : Chain m l x) {i} (hi : i ≤ m+1) :
    X m (coord m l x) i = x i := by
  unfold X
  split
  next he => rw [coordB h he, sub_sub_cancel]
  next he => rw [show i=m+1 by omega, coordA h (le_refl m), recoverL h]; ring
end Polygon

/-! ## Domain -/
/-! An elementary domain proof for a single step, reusable at each cut.
No localization or geometric point argument is needed. -/
noncomputable section
namespace Tower
open Polynomial AdjoinRoot
variable {A : Type*} [CommRing A] [IsDomain A] {l z : A}

def sep (l z : A) := ∀ a, l ∣ (1-z)*a → l ∣ a
def rel (l z : A) := C (1-z)*X - C (l*z)
abbrev Next (l z : A) := AdjoinRoot (rel l z)
abbrev inc (l z : A) := of (rel l z)
abbrev last (l z : A) := root (rel l z)

omit [IsDomain A] in
theorem splitOne (p : A[X]) : ∃ t, p = C (p.eval 1) + (1-X)*t := by
  obtain ⟨t,ht⟩ := (X_sub_C_dvd_sub_C_eval (a := 1) (p := p))
  rw [map_one] at ht
  refine ⟨-t, ?_⟩
  calc
    p = C (p.eval 1) + (p - C (p.eval 1)) := by ring
    _ = _ := by rw [ht]; ring

theorem sepX (hl : l ≠ 0) : sep (C l) (X : A[X]) := by
  rintro a ⟨b,hb⟩
  have h := congrArg (eval 1) hb
  simp at h
  have he : b.eval 1 = 0 := h.resolve_left hl
  obtain ⟨t, ht⟩ := splitOne b
  rw [he, map_zero, zero_add] at ht
  have hn : (1-X : A[X]) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by
    simpa using (sub_ne_zero.mp (X_sub_C_ne_zero (1 : A)))))
  refine ⟨t, mul_left_cancel₀ hn ?_⟩
  rw [hb, ht]
  ring

omit [IsDomain A] in
theorem relSep (hs : sep l z) {r : A[X]} (h : C l ∣ rel l z * r) :
    C l ∣ r := by
  have hh : C l ∣ (C (1-z)*r)*X := by
    convert dvd_add h (dvd_mul_of_dvd_left (show C l ∣ C (l*z) by
      rw [map_mul]; exact dvd_mul_right _ _) r) using 1
    unfold rel
    ring
  rw [C_dvd_iff_dvd_coeff] at hh ⊢
  intro i
  have ht := hh (i+1)
  rw [coeff_mul_X, coeff_C_mul] at ht
  exact hs _ ht

theorem regular (hl : l ≠ 0) (hs : sep l z) (a : Next l z)
    (ha : inc l z l * a = 0) : a = 0 := by
  obtain ⟨p,rfl⟩ := mk_surjective a
  unfold inc at ha
  rw [← mk_C, ← map_mul, mk_eq_zero] at ha
  obtain ⟨r, hr⟩ := ha
  obtain ⟨t, ht⟩ := relSep hs (r := r) ⟨p, hr.symm⟩
  apply mk_eq_zero.mpr
  refine ⟨t, mul_left_cancel₀ (C_ne_zero.mpr hl) ?_⟩
  rw [hr, ht]
  ring

theorem nextSep (hl : l ≠ 0) (hs : sep l z) :
    sep (inc l z l) (last l z) := by
  rintro a ⟨b,h⟩
  obtain ⟨p,rfl⟩ := mk_surjective a
  obtain ⟨q,rfl⟩ := mk_surjective b
  have e : rel l z ∣ (1-X)*p-C l*q := by
    rw [← mk_eq_zero, map_sub, map_mul, map_mul, map_sub, map_one, mk_X, mk_C]
    exact sub_eq_zero.mpr h
  obtain ⟨r,hr⟩ := e
  have e1 := congrArg (eval 1) hr
  simp only [eval_sub, eval_mul, eval_one, eval_X, eval_C, rel] at e1
  have d : l ∣ (1-z)*r.eval 1 := by
    refine ⟨z*r.eval 1 - q.eval 1, ?_⟩
    calc
      _ = ((1-z)*1-l*z)*r.eval 1 + l*z*r.eval 1 := by ring
      _ = _ := by rw [← e1]; ring
  obtain ⟨s,hs'⟩ := hs _ d
  obtain ⟨t,ht⟩ := splitOne r
  rw [hs', map_mul] at ht
  have hd : C l ∣ (1-X)*(p-rel l z*t) := by
    refine ⟨q + rel l z * C s, ?_⟩
    calc
      _ = ((1-X)*p - C l*q) + C l*q - (1-X)*rel l z*t := by ring
      _ = _ := by rw [hr, ht]; ring
  obtain ⟨w,hw⟩ := sepX hl _ hd
  refine ⟨mk (rel l z) w, ?_⟩
  have e2 := congrArg (mk (rel l z)) hw
  rw [map_sub, map_mul, mk_self, zero_mul, sub_zero, map_mul, mk_C] at e2
  exact e2

theorem inc_injective (hz : 1-z ≠ 0) (l : A) : Function.Injective (inc l z) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ne
  unfold inc at ha
  rw [← mk_C, mk_eq_zero] at ha
  have h := degree_le_of_dvd ha (C_ne_zero.mpr ne)
  rw [degree_C ne, rel, sub_eq_add_neg, ← map_neg, degree_linear hz] at h
  exact (not_le_of_gt zero_lt_one) h

omit [IsDomain A] in
theorem equation (l z : A) :
    inc l z (1-z) * last l z = inc l z (l*z) := by
  have h := mk_self (f := rel l z)
  change mk (rel l z) (C (1-z)*X-C (l*z)) = 0 at h
  rw [map_sub, map_mul, mk_C, mk_X, mk_C] at h
  exact sub_eq_zero.mp h

omit [IsDomain A] in
theorem clearDen (a : Next l z) :
    ∃ (n : ℕ) (c : A), inc l z (1-z) ^ n * a = inc l z c := by
  obtain ⟨p,rfl⟩ := mk_surjective a
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,a,by rw [pow_zero, one_mul, mk_C]⟩
  | add p q hp hq =>
    obtain ⟨n,c,hc⟩ := hp
    obtain ⟨k,d,hd⟩ := hq
    refine ⟨n+k,(1-z)^k*c+(1-z)^n*d, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hc, ← hd, pow_add]
    ring
  | monomial n a ih =>
    obtain ⟨k,c,hc⟩ := ih
    refine ⟨k+1,c*(l*z), ?_⟩
    rw [pow_succ, pow_succ, ← mul_assoc, map_mul, mk_X]
    change _ * (_ * last l z) = _
    rw [mul_mul_mul_comm, hc, equation, map_mul (inc l z) c]

theorem cancelDen (hl : l ≠ 0) (hs : sep l z) {a : Next l z}
    {n : ℕ} (ha : inc l z (1-z)^n * a = 0) : a = 0 := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    apply ih
    rw [pow_succ', mul_assoc] at ha
    apply regular hl hs
    have e : inc l z l = (inc l z l + last l z) * inc l z (1-z) := by
      rw [mul_comm, mul_add, equation, ← map_mul, ← map_add]
      congr 1
      ring
    rw [e, mul_assoc, ha, mul_zero]

theorem nextDomain (hl : l ≠ 0) (hz : 1-z ≠ 0) (hs : sep l z) :
    IsDomain (Next l z) := by
  have inj := inc_injective hz l
  let : Nontrivial (Next l z) := inj.nontrivial
  let : NoZeroDivisors (Next l z) := by
    constructor
    intro a b hab
    obtain ⟨n,c,hc⟩ := clearDen a
    obtain ⟨k,d,hd⟩ := clearDen b
    have e : c*d = 0 := by
      apply inj
      rw [map_mul, ← hc, ← hd, mul_mul_mul_comm, hab, mul_zero, map_zero]
    rcases mul_eq_zero.mp e with rfl|rfl
    · left
      rw [map_zero] at hc
      exact cancelDen hl hs hc
    · right
      rw [map_zero] at hd
      exact cancelDen hl hs hd
  exact NoZeroDivisors.to_isDomain _
end Tower
end

/-! ## Model -/
noncomputable section
namespace Tower
open Polynomial AdjoinRoot
variable (K : Type) [CommRing K] [IsDomain K]

/-- The auxiliary model need only have existence of evaluation maps.
Uniqueness on the polygon quotient follows separately from its generators. -/
structure Model (k : ℕ) where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  base : K[X][X] →+* R
  inj : Function.Injective base
  x : ℕ → R
  start : x 0 = base X
  eqn : ∀ i < k, (1-x i)*x (i+1) = base (C X) * x i
  good : sep (base (C X)) (x k)
  eval : ∀ {S : Type} [CommRing S] (f : K →+* S) (l : S) (y : ℕ → S),
    (∀ i < k, (1-y i)*y (i+1) = l*y i) →
    ∃ g : R →+* S, (∀ c : K, g (base (C (C c))) = f c) ∧
      g (base (C X)) = l ∧ ∀ i ≤ k, g (x i) = y i
attribute [instance] Model.ring Model.dom

def initial : Model K 0 where
  R := K[X][X]
  base := RingHom.id _
  inj := Function.injective_id
  x := fun _ => X
  start := rfl
  eqn := by intro i hi; omega
  good := sepX X_ne_zero
  eval := by
    intro S _ f l y _
    refine ⟨eval₂RingHom (eval₂RingHom f l) (y 0), ?_, ?_, ?_⟩
    · intro c; simp
    · simp
    · intro i hi
      rw [show i=0 by omega]
      simp

variable {K} {k : ℕ} (M : Model K k)
theorem leftNZ : M.base (C X) ≠ 0 := by
  rw [← map_zero M.base]
  exact M.inj.ne (C_ne_zero.mpr X_ne_zero)

theorem rightNZ : 1-M.x k ≠ 0 := by
  obtain ⟨g,_,_,hy⟩ := M.eval (RingHom.id K) 0 (fun _ => 0) (by simp)
  intro h
  have t := congrArg g h
  rw [map_sub, map_one, hy k le_rfl, map_zero, sub_zero] at t
  exact one_ne_zero t

set_option maxHeartbeats 1800000 in
def extend : Model K (k+1) := by
  let l := M.base (C X)
  let z := M.x k
  let f := inc l z
  let : IsDomain (Next l z) := nextDomain (leftNZ M) (rightNZ M) M.good
  refine { R := Next l z
           base := f.comp M.base
           inj := (inc_injective (rightNZ M) l).comp M.inj
           x := fun i => if i ≤ k then f (M.x i) else last l z
           start := by simp [M.start]
           eqn := ?_
           good := ?_
           eval := ?_ }
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · simp only [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), RingHom.comp_apply]
      have e := equation l z
      rw [map_sub, map_one, map_mul] at e
      exact e
    · simp only [ite_eq_left (le_of_lt lt), ite_eq_left (show i+1 ≤ k from lt),
        RingHom.comp_apply]
      simpa only [map_mul, map_sub, map_one] using congrArg f (M.eqn i lt)
  · simp only [ite_eq_right (Nat.not_succ_le_self _), RingHom.comp_apply]
    exact nextSep (leftNZ M) M.good
  · intro S _ b d y hy
    obtain ⟨g,hb,hd,hx⟩ := M.eval b d y (fun i hi => hy i (by omega))
    have e : eval₂ g (y (k+1)) (rel l z) = 0 := by
      simp only [rel, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C, eval₂_one, map_sub, map_one,
        map_mul, l, z, hd, hx k le_rfl]
      exact sub_eq_zero.mpr (hy k (Nat.lt_succ_self k))
    refine ⟨lift g (y (k+1)) e, ?_, ?_, ?_⟩
    · intro c
      rw [RingHom.comp_apply]
      exact (lift_of e).trans (hb c)
    · rw [RingHom.comp_apply]
      exact (lift_of e).trans hd
    · intro i hi
      split
      next h => exact (lift_of e).trans (hx i h)
      next h =>
        rw [show i=k+1 by omega]
        exact lift_root e

def tower (K : Type) [CommRing K] [IsDomain K] : (k : ℕ) → Model K k
  | 0 => initial K
  | n+1 => extend (tower K n)

end Tower
end

/-! ## IdealRows -/
noncomputable section
namespace Polygon
variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S] {m : ℕ}

def rows (m : ℕ) (u : ℕ → R) : Set R := {p |
  p = u 0 + A u m - 1 ∨ p = u 1 + B m u 0 - 1 ∨ p = u 2 + Q m u 0 - 1 ∨
  p = u (m+3) + P u m - 1 ∨ ∃ i < m, p = u (i+3) + P u i * Q m u (i+1) - 1}

theorem vanish (f : R →+* S) (u : ℕ → R) :
    Ideal.span (rows m u) ≤ RingHom.ker f ↔ Full m (fun i => f (u i)) := by
  rw [Ideal.span_le]
  have aux (p : R) : p ∈ (↑(RingHom.ker f) : Set R) ↔ f p = 0 := Iff.rfl
  constructor
  · intro h
    have h' : ∀ p ∈ rows m u, f p = 0 := fun p hp => (aux p).mp (h hp)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa [B, map_prod, sub_eq_zero] using h' _ (Or.inr (Or.inl rfl))
    · simpa [Q, B, map_prod, sub_eq_zero] using h' _ (Or.inr (Or.inr (Or.inl rfl)))
    · intro i hi
      simpa [P,Q,A,B,map_prod,sub_eq_zero] using
        h' _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,rfl⟩))))
    · simpa [A,map_prod,sub_eq_zero] using h' _ (Or.inl rfl)
    · simpa [P,A,map_prod,sub_eq_zero] using h' _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · intro h p hp
    rw [aux]
    rcases hp with rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩
    · simpa [A,map_prod,sub_eq_zero] using h.zero
    · simpa [B,map_prod,sub_eq_zero] using h.one
    · simpa [Q,B,map_prod,sub_eq_zero] using h.two
    · simpa [P,A,map_prod,sub_eq_zero] using h.last
    · simpa [P,Q,A,B,map_prod,sub_eq_zero] using h.inside i hi

theorem agree {u v : ℕ → R} (h : Full m u) (e : ∀ j ≤ m+3, v j = u j) :
    Full m v := by
  have a (i) (hi : i ≤ m) : A v i = A u i := by
    apply Finset.prod_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    exact e _ (by omega)
  have b (i) : B m v i = B m u i := by
    apply Finset.prod_congr rfl
    intro j _
    exact e _ (by omega)
  have p (i) (hi : i ≤ m) : P v i = P u i := by
    rw [P, P, e 1 (by omega)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    exact a _ (by omega)
  have q (i) : Q m v i = Q m u i := by simp only [Q, b, e 0 (by omega)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [e 1 (by omega), b, h.one]
  · rw [e 2 (by omega), q, h.two]
  · intro i hi
    rw [e _ (by omega), p i (by omega), q, h.inside i hi]
  · rw [e 0 (by omega), a m le_rfl, h.zero]
  · rw [e _ le_rfl, p m le_rfl, h.last]

open MvPolynomial
abbrev Poly (K : Type) [CommRing K] (m : ℕ) := MvPolynomial (Fin (m+4)) K
def varAt (K : Type) [CommRing K] (m j : ℕ) : Poly K m :=
  if h : j < m+4 then MvPolynomial.X ⟨j,h⟩ else 0
def ideal (K : Type) [CommRing K] (m : ℕ) := Ideal.span (rows m (varAt K m))

theorem generic (K : Type) [CommRing K] (m : ℕ) :
    Full m (fun j => Ideal.Quotient.mk (ideal K m) (varAt K m j)) := by
  apply (vanish _ _).mp
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

theorem evalFull (f : K →+* R) {u : ℕ → R} (h : Full m u) :
    ideal K m ≤ RingHom.ker (eval₂Hom f (fun j : Fin (m+4) => u j.val)) := by
  apply (vanish _ _).mpr
  apply agree h
  intro j hj
  simp [varAt, show j < m+4 by omega]

end Polygon
end

/-! ## Prime -/
noncomputable section
namespace Polygon
variable {K S R : Type} [CommRing K] [CommRing S] [CommRing R] {m : ℕ}

theorem mapCoord (g : R →+* S) {l : R} {x : ℕ → R} {d : S} {y : ℕ → S}
    (hl : g l = d) (hx : ∀ i ≤ m+1, g (x i) = y i)
    {j : ℕ} (hj : j ≤ m+3) : g (coord m l x j) = coord m d y j := by
  unfold coord
  split_ifs
  · rw [map_sub, map_one, map_add, hl, hx _ le_rfl]
  · exact hx 0 (by omega)
  · rw [map_add, hl, hx 1 (by omega)]
  · rw [map_sub, map_one, hx m (by omega)]
  · rw [map_sub, map_one, map_mul, map_sub, map_one, map_add, hl,
        hx (j-3) (by omega), hx (j-1) (by omega)]

theorem primeFromModel [IsDomain K] (M : Tower.Model K (m+1)) :
    (ideal K m).IsPrime := by
  let c : K →+* M.R := (M.base.comp Polynomial.C).comp Polynomial.C
  let l := M.base (Polynomial.C Polynomial.X)
  let u := coord m l M.x
  have hc : Chain m l M.x := fun i hi => M.eqn i (by omega)
  let e := MvPolynomial.eval₂Hom c (fun j : Fin (m+4) => u j.val)
  have sub : ideal K m ≤ RingHom.ker e := evalFull c (fromChain hc)
  let π := Ideal.Quotient.mk (ideal K m)
  let v := fun j => π (varAt K m j)
  have hv : Full m v := generic K m
  have ht := toChain hv.toMiddle
  obtain ⟨g,hc',hl,hx⟩ := M.eval (π.comp MvPolynomial.C) (L m v) (X m v)
    (fun i hi => ht i (by omega))
  have factor : g.comp e = π := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact hc' r
    · intro j
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      have h : j.val ≤ m+3 := by omega
      exact (mapCoord g hl hx h).trans ((recoverU hv.toMiddle h).trans (by
        simp [v,varAt,j.isLt]))
  have mem (p : Poly K m) : p ∈ ideal K m ↔ e p = 0 := by
    refine ⟨fun hp => sub hp, fun hp => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change π p = 0
    rw [← factor, RingHom.comp_apply, hp, map_zero]
  rw [Ideal.isPrime_iff]
  constructor
  · intro h
    have e1 := (mem 1).mp (by rw [h]; trivial)
    exact one_ne_zero ((map_one e).symm.trans e1)
  · intro a b
    rw [mem, mem, mem, map_mul]
    exact mul_eq_zero.mp

/-- Primeness in the actual multivariate polynomial ring, with no saturation. -/
theorem polygonPrime (K : Type) [CommRing K] [IsDomain K] (m : ℕ) :
    (ideal K m).IsPrime := primeFromModel (Tower.tower K (m+1))
end Polygon
end

/-! ## Powers -/
namespace Polygon
variable {R : Type*} [CommRing R] {m : ℕ}
def power (m i j : ℕ) : ℕ :=
  if i=j ∨ i+1=j ∨ j+1=i ∨ (i=0 ∧ j=m+3) ∨ (j=0 ∧ i=m+3)
  then 0 else if i<2 ∨ j<2 then 1 else (i-j)+(j-i)-1
def mon (m : ℕ) (u : ℕ → R) (e : ℕ → ℕ) :=
  ∏ j ∈ Finset.range (m+4), u j ^ e j
def System (m : ℕ) (u : ℕ → R) :=
  ∀ i ≤ m+3, u i + mon m u (power m i) = 1

variable (u : ℕ → R)
def single (k j : ℕ) := if j=k then 1 else 0
theorem atom {k : ℕ} (h : k ≤ m+3) : u k = mon m u (single k) := by
  unfold mon single
  rw [Finset.prod_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp
  · intro j _ ne; simp [ne]
theorem merge {e f g : ℕ → ℕ} (h : ∀ j ≤ m+3, e j + f j = g j) :
    mon m u e * mon m u f = mon m u g := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← pow_add, h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
theorem same {e f : ℕ → ℕ} (h : ∀ j ≤ m+3, e j = f j) :
    mon m u e = mon m u f := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

def ea (i j : ℕ) := if 2 ≤ j ∧ j ≤ i+2 then 1 else 0
def eb (i j : ℕ) := if i+3 ≤ j then 1 else 0
def ep (i j : ℕ) := if j=1 then 1 else if 2 ≤ j then i+2-j else 0
def eqnQ (i j : ℕ) := if j=0 then 1 else j-(i+3)

theorem powerA {i} (hi : i ≤ m) : A u i = mon m u (ea i) := by
  induction i with
  | zero =>
    rw [A_zero, atom u (show 2 ≤ m+3 by omega)]
    apply same
    intro j hj; unfold single ea; split_ifs <;> omega
  | succ i ih =>
    rw [nextA, ih (by omega), atom u (show i+3 ≤ m+3 by omega)]
    apply merge
    intro j hj; unfold single ea; split_ifs <;> omega
theorem powerB {i} (hi : i ≤ m) : B m u i = mon m u (eb i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [B_end, atom u (le_refl (m+3))]
    apply same
    intro j hj; unfold single eb; split_ifs <;> omega
  | of_succ i lt ih =>
    rw [prevB u lt, ih, atom u (show i+3 ≤ m+3 by omega)]
    apply merge
    intro j hj; unfold single eb; split_ifs <;> omega
theorem powerP {i} (hi : i ≤ m) : P u i = mon m u (ep i) := by
  induction i with
  | zero =>
    rw [P_zero, atom u (show 1 ≤ m+3 by omega)]
    apply same
    intro j hj; unfold single ep; split_ifs <;> omega
  | succ i ih =>
    rw [nextP, ih (by omega), powerA u (show i ≤ m by omega)]
    apply merge
    intro j hj; unfold ea ep; split_ifs <;> omega
theorem powerQ {i} (hi : i ≤ m) : Q m u i = mon m u (eqnQ i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [Q_end, atom u (show 0 ≤ m+3 by omega)]
    apply same
    intro j hj; unfold single eqnQ; split_ifs <;> omega
  | of_succ i lt ih =>
    rw [prevQ u lt, ih, powerB u lt]
    apply merge
    intro j hj; unfold eb eqnQ; split_ifs <;> omega

set_option maxHeartbeats 1200000 in
theorem system_iff : System m u ↔ Full m u := by
  have a : A u m = mon m u (power m 0) := by
    rw [powerA u le_rfl]; apply same
    intro j hj; unfold ea power; split_ifs <;> first | rfl | omega | (simp_all only [and_false,or_false,false_or]; omega)
  have b : B m u 0 = mon m u (power m 1) := by
    rw [powerB u (Nat.zero_le m)]; apply same
    intro j hj; unfold eb power; split_ifs <;> first | rfl | omega | (simp_all only [false_and,false_or]; omega)
  have q : Q m u 0 = mon m u (power m 2) := by
    rw [powerQ u (Nat.zero_le m)]; apply same
    intro j hj; unfold eqnQ power; split_ifs <;> first | rfl | omega | (simp_all only [false_and,or_false]; omega)
  have p : P u m = mon m u (power m (m+3)) := by
    rw [powerP u le_rfl]; apply same
    intro j hj; unfold ep power; split_ifs <;> first | rfl | omega
  have t (i) (hi : i < m) : P u i * Q m u (i+1) = mon m u (power m (i+3)) := by
    rw [powerP u (le_of_lt hi), powerQ u hi]; apply merge
    intro j hj; unfold ep eqnQ power; split_ifs <;> first | rfl | omega | (simp_all only [false_and,or_false]; omega)
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · rw [b, h 1 (by omega)]
    · rw [q, h 2 (by omega)]
    · intro i hi; rw [t i hi, h _ (by omega)]
    · rw [a, h 0 (by omega)]
    · rw [p, h _ le_rfl]
  · intro h j hj
    match j with
    | 0 => rw [← a, h.zero]
    | 1 => rw [← b, h.one]
    | 2 => rw [← q, h.two]
    | i+3 =>
      by_cases e : i=m
      · subst i; rw [← p, h.last]
      · have hi : i < m := by omega
        rw [← t i hi, h.inside i hi]
end Polygon

/-! ## Boundary -/
namespace Polygon
variable {R : Type*} [CommRing R] {m i a b : ℕ} {u : ℕ → R}
def adj (m i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ (i=0 ∧ j=m+3) ∨ (j=0 ∧ i=m+3)
structure Around (m i a b : ℕ) : Prop where
  hi : i ≤ m+3
  ha : a ≤ m+3
  hb : b ≤ m+3
  ia : adj m i a
  ib : adj m i b
  ne : a ≠ b

theorem neighbors (hi : i ≤ m+3) :
    Around m i (if i=0 then m+3 else i-1) (if i=m+3 then 0 else i+1) := by
  constructor <;> try unfold adj
  all_goals first | assumption | (split_ifs <;> omega)

theorem Around.flip (w : Around m i a b) : Around m i b a :=
  ⟨w.hi,w.hb,w.ha,w.ib,w.ia,w.ne.symm⟩

theorem Around.only (w : Around m i a b) {j} (hj : j ≤ m+3)
    (h : adj m i j) : j = a ∨ j = b := by
  rcases w with ⟨hi,ha,hb,ia,ib,ne⟩
  unfold adj at *
  omega

theorem Around.cross (w : Around m i a b) : power m a b = 1 := by
  rcases w with ⟨hi,ha,hb,ia,ib,ne⟩
  unfold adj at *
  unfold power
  split_ifs <;> omega

theorem power_zero : power m i a = 0 ↔ i=a ∨ adj m i a := by
  unfold power adj
  split
  next h => exact iff_of_true rfl h
  next h =>
    apply iff_of_false _ h
    split <;> omega

theorem hit {j} (h : u i = 0) (hi : i ≤ m+3) (hp : power m j i ≠ 0) :
    mon m u (power m j) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show i<m+4 by omega))
  rw [h, zero_pow hp]

def Line (m i a b : ℕ) (v : ℕ → R) :=
  v i = 0 ∧ v a + v b = 1 ∧ ∀ j ≤ m+3, j ≠ i → j ≠ a → j ≠ b → v j = 1

theorem side (w : Around m i a b)
    (h : ∀ j ≤ m+3, j ≠ i → j ≠ a → j ≠ b → u j = 1) :
    mon m u (power m a) = u b := by
  unfold mon
  rw [Finset.prod_eq_single_of_mem b (Finset.mem_range.mpr (Nat.lt_succ_of_le w.hb))]
  · rw [w.cross, pow_one]
  · intro j hj ne
    by_cases ji : j = i
    · subst j
      have ha := w.ia
      have e : power m a i = 0 := by
        apply power_zero.mpr
        unfold adj at *
        omega
      rw [e,pow_zero]
    by_cases ja : j = a
    · subst j; rw [power_zero.mpr (Or.inl rfl),pow_zero]
    rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ji ja ne, one_pow]

theorem outside (w : Around m i a b) {j} (hj : j ≤ m+3)
    (ji : j ≠ i) (ja : j ≠ a) (jb : j ≠ b) : power m j i ≠ 0 := by
  intro e
  have ha := (power_zero.mp e).resolve_left ji
  have h : adj m i j := by unfold adj at *; omega
  exact (w.only hj h).elim ja jb

theorem sectionLine (w : Around m i a b) :
    (System m u ∧ u i = 0) ↔ Line m i a b u := by
  constructor
  · rintro ⟨h,h0⟩
    have f : ∀ j ≤ m+3, j ≠ i → j ≠ a → j ≠ b → u j = 1 := by
      intro j hj ji ja jb
      have e := h j hj
      rw [hit h0 w.hi (outside w hj ji ja jb), add_zero] at e
      exact e
    exact ⟨h0, by rw [← side w f]; exact h a w.ha, f⟩
  · rintro ⟨h0,s,f⟩
    refine ⟨?_,h0⟩
    intro j hj
    by_cases ji : j=i
    · subst j
      rw [h0,zero_add]
      apply Finset.prod_eq_one
      intro k hk
      by_cases e : power m i k = 0
      · rw [e,pow_zero]
      have nk : k ≠ i := fun h => e (power_zero.mpr (Or.inl h.symm))
      have na : k ≠ a := by rintro rfl; exact e (power_zero.mpr (Or.inr w.ia))
      have nb : k ≠ b := by rintro rfl; exact e (power_zero.mpr (Or.inr w.ib))
      rw [f k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) nk na nb,one_pow]
    by_cases ja : j=a
    · subst j; rw [side w f,s]
    by_cases jb : j=b
    · subst j
      rw [side w.flip (fun k hk ki kb ka => f k hk ki ka kb),add_comm,s]
    rw [hit h0 w.hi (outside w hj ji ja jb),f j hj ji ja jb,add_zero]

theorem crossing (w : Around m i a b) :
    (System m u ∧ u i = 0 ∧ u a = 0) ↔
    (u i = 0 ∧ u a = 0 ∧ ∀ j ≤ m+3, j ≠ i → j ≠ a → u j = 1) := by
  rw [← and_assoc, sectionLine w]
  constructor
  · rintro ⟨⟨h0,s,f⟩,ha⟩
    refine ⟨h0,ha,?_⟩
    intro j hj ji ja
    by_cases jb : j=b
    · rw [jb]; simpa [ha] using s
    exact f j hj ji ja jb
  · rintro ⟨h0,ha,f⟩
    have bi : b ≠ i := by have := w.ib; unfold adj at *; omega
    exact ⟨⟨h0, by rw [ha,zero_add,f b w.hb bi w.ne.symm],
      fun j hj ji ja _ => f j hj ji ja⟩,ha⟩
end Polygon

/-! ## Equations -/
noncomputable section
namespace Polygon
variable {K : Type} [CommRing K] {m : ℕ}

/-- The ideal using exactly the displayed exponents, with rows in [s,t]. -/
def equations (K : Type) [CommRing K] (m s t : ℕ) :=
  Ideal.span {p : Poly K m | ∃ i, s ≤ i ∧ i ≤ t ∧
    p = varAt K m i + mon m (varAt K m) (power m i) - 1}

theorem quotientTest (J : Ideal (Poly K m)) (s t : ℕ) :
    equations K m s t ≤ J ↔
    ∀ i, s ≤ i → i ≤ t →
      Ideal.Quotient.mk J (varAt K m i) +
        mon m (fun j => Ideal.Quotient.mk J (varAt K m j)) (power m i) = 1 := by
  rw [equations, Ideal.span_le]
  constructor
  · intro h i lo hi
    have e : varAt K m i + mon m (varAt K m) (power m i) - 1 ∈ J :=
      h ⟨i,lo,hi,rfl⟩
    simpa [mon,map_prod,sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr e
  · rintro h p ⟨i,lo,hi,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [mon,map_prod,sub_eq_zero] using h i lo hi

theorem eqIdeal (K : Type) [CommRing K] (m : ℕ) :
    equations K m 0 (m+3) = ideal K m := by
  apply le_antisymm
  · rw [quotientTest]
    intro i _ hi
    exact ((system_iff _).mpr (generic K m)) i hi
  · let J := equations K m 0 (m+3)
    let f := Ideal.Quotient.mk J
    have h : System m (fun j => f (varAt K m j)) :=
      fun i hi => (quotientTest J 0 (m+3)).mp le_rfl i (Nat.zero_le i) hi
    have sub := (vanish f (varAt K m)).mpr ((system_iff _).mp h)
    exact fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mp (sub hp)

theorem equationsPrime (K : Type) [CommRing K] [IsDomain K] (m : ℕ) :
    (equations K m 0 (m+3)).IsPrime := by
  rw [eqIdeal]
  exact polygonPrime K m
end Polygon
end

/-! ## Redundant -/
namespace Polygon
set_option maxHeartbeats 1200000 in
theorem generators (K : Type) [CommRing K] (m : ℕ) :
    equations K m 0 (m+3) = equations K m 1 (m+2) := by
  apply le_antisymm
  · let J := equations K m 1 (m+2)
    let u := fun j => Ideal.Quotient.mk J (varAt K m j)
    have h : ∀ i, 1 ≤ i → i ≤ m+2 → u i + mon m u (power m i) = 1 :=
      (quotientTest J 1 (m+2)).mp le_rfl
    have b : B m u 0 = mon m u (power m 1) := by
      rw [powerB u (Nat.zero_le m)]; apply same
      intro j hj; unfold eb power; split_ifs <;> first | rfl | omega | (simp_all only [false_and,false_or]; omega)
    have q : Q m u 0 = mon m u (power m 2) := by
      rw [powerQ u (Nat.zero_le m)]; apply same
      intro j hj; unfold eqnQ power; split_ifs <;> first | rfl | omega | (simp_all only [false_and,or_false]; omega)
    have t (i) (hi : i < m) : P u i * Q m u (i+1) = mon m u (power m (i+3)) := by
      rw [powerP u (le_of_lt hi), powerQ u hi]; apply merge
      intro j hj; unfold ep eqnQ power; split_ifs <;> first | rfl | omega | (simp_all only [false_and,or_false]; omega)
    have hm : Middle m u := by
      constructor
      · rw [b,h 1 le_rfl (by omega)]
      · rw [q,h 2 (by omega) (by omega)]
      · intro i hi; rw [t i hi,h _ (by omega) (by omega)]
    apply (quotientTest J 0 (m+3)).mpr
    exact fun i _ hi => ((system_iff u).mpr ((middle_iff u).mp hm)) i hi
  · rw [quotientTest]
    intro i _ hi
    exact (quotientTest _ 0 (m+3)).mp le_rfl i (by omega) (by omega)
end Polygon

/-! ## Frac -/
noncomputable section
namespace Tower
open Polynomial
variable {K : Type} [CommRing K] [IsDomain K] {n : ℕ}

def Fractions (M : Model K n) :=
  ∀ a : M.R, ∃ p q : K[X][X], q ≠ 0 ∧ M.base q * a = M.base p

theorem fracStep (M : Model K n) (h : Fractions M) : Fractions (extend M) := by
  let l := M.base (C X)
  let z := M.x n
  let f := inc l z
  intro a
  change Next l z at a
  obtain ⟨k,c,e⟩ := clearDen a
  obtain ⟨p,q,nq,ea⟩ := h ((1-z)^k)
  obtain ⟨r,s,ns,ec⟩ := h c
  have np : p ≠ 0 := by
    intro hp
    rw [hp,map_zero] at ea
    have nq' : M.base q ≠ 0 := by
      rw [← map_zero M.base]; exact M.inj.ne nq
    exact mul_ne_zero nq' (pow_ne_zero k (rightNZ M)) ea
  refine ⟨q*r,s*p,mul_ne_zero ns np,?_⟩
  change f (M.base (s*p))*a = f (M.base (q*r))
  rw [map_mul M.base, ← ea, map_mul M.base, ← ec, map_mul f, map_mul f, map_pow f,
      map_mul f, map_mul f, mul_assoc, mul_assoc, e]
  ring

theorem fracTower (K : Type) [CommRing K] [IsDomain K] (n : ℕ) :
    Fractions (tower K n) := by
  induction n with
  | zero =>
    change Fractions (initial K)
    intro a
    exact ⟨a,1,one_ne_zero,one_mul _⟩
  | succ k ih => exact fracStep (tower K k) ih

end Tower

namespace Polygon
variable {K : Type} [CommRing K] {m : ℕ}

/-- Injective polynomial parameters and rational generation of the entire quotient. -/
def TwoParameters (K : Type) [CommRing K] (m : ℕ) : Prop :=
  ∃ b : Polynomial (Polynomial K) →+* (Poly K m ⧸ ideal K m),
    Function.Injective b ∧
    (∀ c : K, b (Polynomial.C (Polynomial.C c)) =
        Ideal.Quotient.mk (ideal K m) (MvPolynomial.C c)) ∧
    ∀ a, ∃ p q, q ≠ 0 ∧ b q * a = b p

theorem twoFromModel (M : Tower.Model K (m+1)) (hf : Tower.Fractions M) :
    TwoParameters K m := by
  let c : K →+* M.R := (M.base.comp Polynomial.C).comp Polynomial.C
  let l := M.base (Polynomial.C Polynomial.X)
  let u := coord m l M.x
  have hc : Chain m l M.x := fun i hi => M.eqn i (by omega)
  let e := MvPolynomial.eval₂Hom c (fun j : Fin (m+4) => u j.val)
  have sub : ideal K m ≤ RingHom.ker e := evalFull c (fromChain hc)
  let π := Ideal.Quotient.mk (ideal K m)
  let v := fun j => π (varAt K m j)
  have hv : Full m v := generic K m
  have ht := toChain hv.toMiddle
  obtain ⟨g,hc',hl,hx⟩ := M.eval (π.comp MvPolynomial.C) (L m v) (X m v)
    (fun i hi => ht i (by omega))
  have factor : g.comp e = π := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact hc' r
    · intro j
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      have h : j.val ≤ m+3 := by omega
      exact (mapCoord g hl hx h).trans ((recoverU hv.toMiddle h).trans (by
        simp [v,varAt,j.isLt]))
  let E := Ideal.Quotient.lift (ideal K m) e (fun _ h => sub h)
  have eu (j) (hj : j ≤ m+3) : E (v j) = u j := by
    change e (varAt K m j) = _
    simp [e,varAt,show j < m+4 by omega]
  have el : E (L m v) = l := by
    rw [← recoverL hc]
    change E (L m v) = L m u
    simp only [L,A_zero,B,map_mul,map_prod,eu 2 (by omega)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact eu _ (by omega)
  have ex : E (X m v 0) = M.x 0 := by
    rw [← recoverX hc (Nat.zero_le (m+1))]
    change E (X m v 0) = X m u 0
    simp only [X, ite_eq_left (Nat.zero_le _),B,map_sub,map_one,map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact eu _ (by omega)
  have back : E.comp (g.comp M.base) = M.base := by
    apply Polynomial.ringHom_ext
    · have cEq : (E.comp (g.comp M.base)).comp Polynomial.C =
          M.base.comp Polynomial.C := by
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply,hc']
          change e (MvPolynomial.C r) = _
          exact MvPolynomial.eval₂Hom_C _ _ _
        · simp only [RingHom.comp_apply,hl]; exact el
      exact fun p => DFunLike.congr_fun cEq p
    · simp only [RingHom.comp_apply,← M.start,hx 0 (Nat.zero_le _)]
      exact ex
  refine ⟨g.comp M.base,?_,hc',?_⟩
  · intro p q hp
    apply M.inj
    have eq := congrArg E hp
    change (E.comp (g.comp M.base)) p = (E.comp (g.comp M.base)) q at eq
    rwa [back] at eq
  · intro a
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p,q,nq,hm⟩ := hf (e w)
    refine ⟨p,q,nq,?_⟩
    change g (M.base q) * π w = g (M.base p)
    rw [← factor, RingHom.comp_apply, ← map_mul,hm]

theorem rationalSurface (K : Type) [CommRing K] [IsDomain K] (m : ℕ) :
    TwoParameters K m :=
  twoFromModel (Tower.tower K (m+1)) (Tower.fracTower K (m+1))
end Polygon
end
