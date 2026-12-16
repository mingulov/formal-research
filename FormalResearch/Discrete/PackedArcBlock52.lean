import FormalResearch.Discrete.PackedArcBlock41

/-!
# Kernel-checked elimination, steps 42 to 52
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

def arcSet52 : ℕ :=
  arcSet41 ||| arcOrbit 663 ||| arcOrbit 397 ||| arcOrbit 639 |||
    arcOrbit 443 ||| arcOrbit 437 ||| arcOrbit 425 ||| arcOrbit 393 |||
    arcOrbit 389 ||| arcOrbit 383 ||| arcOrbit 371 ||| arcOrbit 373

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_clear52 (cl : ArcClosed c) (r : ArcRelations c) :
    ArcCleared c arcSet52 := by
  have z41 := arc_clear41 cl r
  have z42 := arc_step cl r z41 663 429 672 420 2 (by decide) (by decide)
  have z43 := arc_step cl r z42 397 397 721 73 2 (by decide) (by decide)
  have z44 := arc_step cl r z43 639 213 723 129 2 (by decide) (by decide)
  have z45 := arc_step cl r z44 443 443 722 164 2 (by decide) (by decide)
  have z46 := arc_step cl r z45 437 293 683 47 2 (by decide) (by decide)
  have z47 := arc_step cl r z46 425 425 668 182 2 (by decide) (by decide)
  have z48 := arc_step cl r z47 393 393 726 60 2 (by decide) (by decide)
  have z49 := arc_step cl r z48 389 389 722 56 2 (by decide) (by decide)
  have z50 := arc_step cl r z49 383 383 710 56 2 (by decide) (by decide)
  have z51 := arc_step cl r z50 371 371 722 20 2 (by decide) (by decide)
  have z52 := arc_step cl r z51 373 373 726 20 2 (by decide) (by decide)
  exact z52

end FormalResearch.Discrete.Tight.Packed
