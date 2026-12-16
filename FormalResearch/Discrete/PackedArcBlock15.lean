import FormalResearch.Discrete.PackedArcBlock6

/-!
# Kernel-checked elimination, steps 7 to 15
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

def arcSet15 : ℕ :=
  arcSet6 ||| arcOrbit 593 ||| arcOrbit 721 ||| arcOrbit 431 |||
    arcOrbit 403 ||| arcOrbit 557 ||| arcOrbit 467 ||| arcOrbit 401 |||
    arcOrbit 395 ||| arcOrbit 455

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear15 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet15 := by
  have z6 := arc_clear6 cl r
  have z7 := arc_step cl r z6 593 593 593 593 1 (by decide) (by decide)
  have z8 := arc_step cl r z7 721 483 726 478 1 (by decide) (by decide)
  have z9 := arc_step cl r z8 431 431 674 188 2 (by decide) (by decide)
  have z10 := arc_step cl r z9 403 377 727 53 2 (by decide) (by decide)
  have z11 := arc_step cl r z10 557 215 719 53 1 (by decide) (by decide)
  have z12 := arc_step cl r z11 467 467 710 224 1 (by decide) (by decide)
  have z13 := arc_step cl r z12 401 401 728 74 1 (by decide) (by decide)
  have z14 := arc_step cl r z13 395 395 719 71 2 (by decide) (by decide)
  have z15 := arc_step cl r z14 455 455 728 182 2 (by decide) (by decide)
  exact z15

end FormalResearch.Discrete.Tight.Packed
