module

public import Certificate

public section

/-!
# Proved solution

The definitions are those of `Polygons.lean` and `Certificate.lean`, which coincide with the
definitions in `Challenge.lean`. The proof is `Polygon.allPolygons`.
-/

namespace Polygon

theorem Palomar.all_polygons (K : Type) [CommRing K] [IsDomain K] (m : ℕ) :
    Certificate K m :=
  allPolygons K m

end Polygon
