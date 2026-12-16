import FormalResearch.Discrete.PackedArcBlock52

/-!
# Kernel-checked elimination, steps 53 to 61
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

def arcSet61 : ℕ :=
  arcSet52 ||| arcOrbit 702 ||| arcOrbit 596 ||| arcOrbit 578 |||
    arcOrbit 468 ||| arcOrbit 510 ||| arcOrbit 524 ||| arcOrbit 462 |||
    arcOrbit 558 ||| arcOrbit 460

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear61 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet61 := by
  have z52 := arc_clear52 cl r
  have z53 := arc_step cl r z52 702 234 459 477 1 (by decide) (by decide)
  have z54 := arc_step cl r z53 596 596 677 515 2 (by decide) (by decide)
  have z55 := arc_step cl r z54 578 578 659 497 1 (by decide) (by decide)
  have z56 := arc_step cl r z55 468 468 711 225 1 (by decide) (by decide)
  have z57 := arc_step cl r z56 510 510 510 510 1 (by decide) (by decide)
  have z58 := arc_step cl r z57 524 524 551 497 1 (by decide) (by decide)
  have z59 := arc_step cl r z58 462 462 705 219 2 (by decide) (by decide)
  have z60 := arc_step cl r z59 558 186 588 156 2 (by decide) (by decide)
  have z61 := arc_step cl r z60 460 396 711 145 2 (by decide) (by decide)
  exact z61

end FormalResearch.Discrete.Tight.Packed
