import FormalResearch.Discrete.PackedArcBlock23

/-!
# Kernel-checked elimination, steps 24 to 31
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

def arcSet31 : ℕ :=
  arcSet23 ||| arcOrbit 376 ||| arcOrbit 590 ||| arcOrbit 560 |||
    arcOrbit 554 ||| arcOrbit 640 ||| arcOrbit 452 ||| arcOrbit 374 |||
    arcOrbit 392

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear31 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet31 := by
  have z23 := arc_clear23 cl r
  have z24 := arc_step cl r z23 376 376 727 25 1 (by decide) (by decide)
  have z25 := arc_step cl r z24 590 214 700 104 2 (by decide) (by decide)
  have z26 := arc_step cl r z25 560 224 716 68 1 (by decide) (by decide)
  have z27 := arc_step cl r z26 554 206 710 50 1 (by decide) (by decide)
  have z28 := arc_step cl r z27 640 152 724 68 2 (by decide) (by decide)
  have z29 := arc_step cl r z28 452 452 722 182 2 (by decide) (by decide)
  have z30 := arc_step cl r z29 374 374 728 20 2 (by decide) (by decide)
  have z31 := arc_step cl r z30 392 392 728 56 2 (by decide) (by decide)
  exact z31

end FormalResearch.Discrete.Tight.Packed
