import FormalResearch.Discrete.PackedArcStep

/-!
# Kernel-checked elimination, steps 1 to 6
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000

def arcSet6 : ℕ :=
  0 ||| arcOrbit 728 ||| arcOrbit 701 ||| arcOrbit 674 |||
    arcOrbit 484 ||| arcOrbit 458 ||| arcOrbit 476

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear6 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet6 := by
  have z0 := arc_empty c
  have z1 := arc_step cl r z0 728 728 723 5 1 (by decide) (by decide)
  have z2 := arc_step cl r z1 701 485 728 458 1 (by decide) (by decide)
  have z3 := arc_step cl r z2 674 242 458 458 1 (by decide) (by decide)
  have z4 := arc_step cl r z3 484 404 727 161 2 (by decide) (by decide)
  have z5 := arc_step cl r z4 458 458 728 188 2 (by decide) (by decide)
  have z6 := arc_step cl r z5 476 476 728 224 1 (by decide) (by decide)
  exact z6

end FormalResearch.Discrete.Tight.Packed
