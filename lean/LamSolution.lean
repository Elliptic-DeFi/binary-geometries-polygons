module
public import LamGeometry

public section
namespace Lam

theorem heptagon_counterexample :
    Binary (polygon 7) (fun i j => Polygon.power 3 i.val j.val) ∧ ¬ Conjecture214 :=
  ⟨Seven.binary, Seven.counterexample⟩

#print axioms Lam.heptagon_counterexample
end Lam
