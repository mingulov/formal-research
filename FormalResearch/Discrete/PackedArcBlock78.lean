import FormalResearch.Discrete.PackedArcBlock70

/-!
# Kernel-checked elimination, steps 71 to 78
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

def arcSet78 : ℕ :=
  arcSet70 ||| arcOrbit 438 ||| arcOrbit 550 ||| arcOrbit 388 |||
    arcOrbit 546 ||| arcOrbit 384 ||| arcOrbit 420 ||| arcOrbit 370 |||
    arcOrbit 364

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear78 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet78 := by
  have z70 := arc_clear70 cl r
  have z71 := arc_step cl r z70 438 438 708 168 2 (by decide) (by decide)
  have z72 := arc_step cl r z71 550 194 706 38 1 (by decide) (by decide)
  have z73 := arc_step cl r z72 388 372 720 40 1 (by decide) (by decide)
  have z74 := arc_step cl r z73 546 182 658 70 1 (by decide) (by decide)
  have z75 := arc_step cl r z74 384 384 708 60 2 (by decide) (by decide)
  have z76 := arc_step cl r z75 420 420 672 168 2 (by decide) (by decide)
  have z77 := arc_step cl r z76 370 370 720 20 2 (by decide) (by decide)
  have z78 := arc_step cl r z77 364 364 708 20 2 (by decide) (by decide)
  exact z78

end FormalResearch.Discrete.Tight.Packed
