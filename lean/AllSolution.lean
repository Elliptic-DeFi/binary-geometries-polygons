module
public import AllGeometry

public section

theorem all_polygons_binary (m : ℕ) :
    Lam.Binary (Lam.polygon (m + 4)) (fun i j => Polygon.power m i.val j.val) :=
  Cycles.binary

/-- At each excluded size the equivalence in Conjecture 2.14 fails. -/
theorem conjecture214_fails_at (n : ℕ) (hn : 4 ≤ n) (hout : n ∉ ([4,5,6,8] : List ℕ)) :
    ¬ ((∃ a : Lam.Powers n, Lam.Binary (Lam.polygon n) a) ↔ n ∈ ([4,5,6,8] : List ℕ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  exact fun h => hout (h.mp ⟨_, all_polygons_binary m⟩)

#print axioms all_polygons_binary
#print axioms conjecture214_fails_at
