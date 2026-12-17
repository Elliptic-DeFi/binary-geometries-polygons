module
public import LamGeometry

@[expose] public section
noncomputable section
namespace LamControls
open Lam Seven

def altered : Powers 7 := fun i j => if i=0 ∧ j=2 then 0 else E i j

theorem wrongExponent : ¬ Binary (polygon 7) altered := by
  intro h
  have ha := (pair 0 2).mp ((h.2.1 0 2).mp (by simp [altered]))
  simp [Polygon.adj] at ha

theorem disjoint : ¬ (face E {0,2}).Nonempty := by
  intro h
  have ha := (pair 0 2).mp ((incidence _).mp h)
  simp [Polygon.adj] at ha

theorem badSystem : ¬ Binary (polygon 7) (fun _ _ => 0) := by
  intro h
  have v : (fun _ : Fin 7 => (0:ℂ)) ∈ face (fun _ _ => 0) {0,2} := by simp [face,locus]
  have ha := (pair 0 2).mp ((h.2.2.1 _).mp ⟨_,v⟩)
  simp [Polygon.adj] at ha

#print axioms wrongExponent
#print axioms disjoint
#print axioms badSystem
end LamControls
