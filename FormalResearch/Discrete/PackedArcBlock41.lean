import FormalResearch.Discrete.PackedArcBlock31

/-!
# Kernel-checked elimination, steps 32 to 41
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

def arcSet41 : ℕ :=
  arcSet31 ||| arcOrbit 575 ||| arcOrbit 521 ||| arcOrbit 703 |||
    arcOrbit 413 ||| arcOrbit 605 ||| arcOrbit 471 ||| arcOrbit 561 |||
    arcOrbit 399 ||| arcOrbit 551 ||| arcOrbit 465

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear41 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet41 := by
  have z31 := arc_clear31 cl r
  have z32 := arc_step cl r z31 575 575 575 575 2 (by decide) (by decide)
  have z33 := arc_step cl r z32 521 521 494 548 2 (by decide) (by decide)
  have z34 := arc_step cl r z33 703 477 703 477 2 (by decide) (by decide)
  have z35 := arc_step cl r z34 413 413 656 170 1 (by decide) (by decide)
  have z36 := arc_step cl r z35 605 605 713 497 1 (by decide) (by decide)
  have z37 := arc_step cl r z36 471 471 723 219 2 (by decide) (by decide)
  have z38 := arc_step cl r z37 561 561 561 561 1 (by decide) (by decide)
  have z39 := arc_step cl r z38 399 399 723 75 1 (by decide) (by decide)
  have z40 := arc_step cl r z39 551 317 551 317 2 (by decide) (by decide)
  have z41 := arc_step cl r z40 465 465 708 222 1 (by decide) (by decide)
  exact z41

end FormalResearch.Discrete.Tight.Packed
