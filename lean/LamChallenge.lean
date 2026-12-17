module
public import LamGeometry

public section
namespace Lam

theorem heptagon_counterexample :
    Binary (polygon 7) (fun i j => Polygon.power 3 i.val j.val) ∧ ¬ Conjecture214 := by
  refine ⟨Seven.binary, fun h => ?_⟩
  have bad := (h 7 (by decide)).mp ⟨Seven.E, Seven.binary⟩
  simp at bad
end Lam
