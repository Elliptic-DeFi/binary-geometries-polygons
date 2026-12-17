module
public import AllSolution

@[expose] public section
noncomputable section
namespace AllControls
open Lam Cycles

variable (m : ℕ)
def opposite : Fin (m+4) := ⟨2, by omega⟩
theorem nonedge : ¬ D m {0, opposite m} := by
  rw [pair]
  simp only [opposite, Fin.ext_iff, Fin.val_zero, Polygon.adj]
  omega

/-- Drop the exponent on the ordered pair (0,2) from one to zero. -/
def altered : Powers (m+4) := fun i j =>
  if i = 0 ∧ j = opposite m then 0 else E m i j

theorem wrongExponent : ¬ Binary (polygon (m+4)) (altered m) := by
  intro h
  exact nonedge m ((h.2.1 0 (opposite m)).mp (by simp [altered]))

theorem disjoint : ¬ (face (E m) {0,opposite m}).Nonempty :=
  fun h => nonedge m ((incidence _).mp h)

theorem badSystem : ¬ Binary (polygon (m+4)) (fun _ _ => 0) := by
  intro h
  have v : (fun _ : Fin (m+4) => (0:ℂ)) ∈ face (fun _ _ => 0) {0,opposite m} := by
    simp [face,locus]
  exact nonedge m ((h.2.2.1 _).mp ⟨_,v⟩)

/-- The general theorem specializes to the exact heptagon statement. -/
theorem heptagon : Binary (polygon 7) (fun i j => Polygon.power 3 i.val j.val) ∧
    ¬ Conjecture214 :=
  ⟨all_polygons_binary 3, fun h => conjecture214_fails_at 7 (by decide) (by decide)
    (h 7 (by decide))⟩

theorem square : ∀ i j : Fin 4,
    E 0 i j = if (i.val+2)%4 = j.val then 1 else 0 := by decide
theorem pentagon : ∀ i j : Fin 5,
    E 1 i j = if (i.val+2)%5 = j.val ∨ (i.val+3)%5 = j.val then 1 else 0 := by decide

/-- Lam 2.12 and 2.13 have asymmetric matrices, in cyclic order starting at u₁. -/
def lamHex (i j : Fin 6) : ℕ :=
  (if i.val % 2 = 0 then [0,0,1,1,1,0] else [0,0,1,2,1,0])[(j.val+6-i.val)%6]!
def lamOct (i j : Fin 8) : ℕ :=
  (if i.val % 2 = 0 then [0,0,1,1,2,1,1,0] else [0,0,1,3,2,3,1,0])[(j.val+8-i.val)%8]!

theorem hexagon : (∀ i j : Fin 6, E 2 i j = E 2 j i) ∧
    E 2 2 5 = 2 ∧ lamHex 0 3 ≠ lamHex 3 0 := by decide
theorem octagon : (∀ i j : Fin 8, E 4 i j = E 4 j i) ∧
    E 4 2 7 = 4 ∧ lamOct 0 3 ≠ lamOct 3 0 := by decide

#print axioms wrongExponent
#print axioms disjoint
#print axioms badSystem
end AllControls
