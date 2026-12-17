import FlagSpecCert

open FlagSpecCert.LocalFlag

/-- NEG-04 (`BUG2b`): Complete graph `K_5` is NOT triangle-free; claiming `isTriangleFreeBool = true`
fails kernel elaboration. -/
theorem neg_04_k5_triangle_free_false :
    isTriangleFreeBool 5 (completeAdj 5) = true := by
  decide
