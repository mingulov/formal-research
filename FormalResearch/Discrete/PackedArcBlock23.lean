import FormalResearch.Discrete.PackedArcBlock15

/-!
# Kernel-checked elimination, steps 16 to 23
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

def arcSet23 : ℕ :=
  arcSet15 ||| arcOrbit 602 ||| arcOrbit 480 ||| arcOrbit 720 |||
    arcOrbit 564 ||| arcOrbit 478 ||| arcOrbit 440 ||| arcOrbit 422 |||
    arcOrbit 430

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear23 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet23 := by
  have z15 := arc_clear15 cl r
  have z16 := arc_step cl r z15 602 602 656 548 2 (by decide) (by decide)
  have z17 := arc_step cl r z16 480 480 477 483 1 (by decide) (by decide)
  have z18 := arc_step cl r z17 720 240 723 237 1 (by decide) (by decide)
  have z19 := arc_step cl r z18 564 188 699 53 1 (by decide) (by decide)
  have z20 := arc_step cl r z19 478 402 726 154 1 (by decide) (by decide)
  have z21 := arc_step cl r z20 440 440 710 170 1 (by decide) (by decide)
  have z22 := arc_step cl r z21 422 422 674 170 1 (by decide) (by decide)
  have z23 := arc_step cl r z22 430 430 673 187 1 (by decide) (by decide)
  exact z23

end FormalResearch.Discrete.Tight.Packed
