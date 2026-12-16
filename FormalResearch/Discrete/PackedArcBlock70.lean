import FormalResearch.Discrete.PackedArcBlock61

/-!
# Kernel-checked elimination, steps 62 to 70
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

def arcSet70 : ℕ :=
  arcSet61 ||| arcOrbit 434 ||| arcOrbit 416 ||| arcOrbit 410 |||
    arcOrbit 380 ||| arcOrbit 606 ||| arcOrbit 444 ||| arcOrbit 600 |||
    arcOrbit 390 ||| arcOrbit 588

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear70 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet70 := by
  have z61 := arc_clear61 cl r
  have z62 := arc_step cl r z61 434 434 704 164 2 (by decide) (by decide)
  have z63 := arc_step cl r z62 416 416 668 164 2 (by decide) (by decide)
  have z64 := arc_step cl r z63 410 410 656 164 2 (by decide) (by decide)
  have z65 := arc_step cl r z64 380 380 704 56 2 (by decide) (by decide)
  have z66 := arc_step cl r z65 606 606 720 492 2 (by decide) (by decide)
  have z67 := arc_step cl r z66 444 444 720 168 2 (by decide) (by decide)
  have z68 := arc_step cl r z67 600 304 628 276 2 (by decide) (by decide)
  have z69 := arc_step cl r z68 390 390 720 60 2 (by decide) (by decide)
  have z70 := arc_step cl r z69 588 588 672 504 2 (by decide) (by decide)
  exact z70

end FormalResearch.Discrete.Tight.Packed
