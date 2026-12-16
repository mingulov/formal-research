import FormalResearch.Discrete.StarWiring

/-!
# All local clocks survive simultaneously

These are necessary conditions only. No independence of leaf
phases or of the common hub is assumed.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

variable [NeZero l] {f : Frame k d e} {loc : Role k ≃ Fin r} {u : Fin l → Role k → J}
  {B : Beacons d J} {M : Bank d e (PairTable J)} {Y : Phases l r}

def output (f : Frame k d e) (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (M : Bank d e (PairTable J)) : Bank d e Trice :=
  (fun j => result (sites f j loc) (line f j u) (M.1 j),fun j => link f loc u j (M.2 j))

def target (f : Frame k d e) (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : Beacons d J) : Bank d e Trice :=
  (fun j => needed (sites f j loc) (line f j u) (B j),0)

def Returns (f : Frame k d e) (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : Beacons d J) :=
  ∀ j, ∑ t, B j (triggerKey (sites f j loc) (line f j u) t) = 0

theorem leaf_turn (h : Consistent loc u (joint f B M) Y) (j : Fin d) (a : Fin 3)
    (ha : a = 0 ∨ a = 1) :
    turn (sites f j loc) (line f j u) (core a) (read (B j) (M.1 j)) = 0 := by
  rw [← wing_turn]
  rcases ha with rfl|rfl
  · rw [arm_left,← joint_leaf f loc u B M,turn_zero h]
  · rw [arm_right,← joint_leaf f loc u B M,turn_zero h]

theorem forced (h : Consistent loc u (joint f B M) Y) :
    output f loc u M = target f loc u B ∧ Returns f loc u B := by
  have g (j : Fin d) := leaf_forces (leaf_turn h j 0 (Or.inl rfl)) (leaf_turn h j 1 (Or.inr rfl))
  refine ⟨Prod.ext (funext fun j => (g j).1) (funext fun j => ?_),fun j => (g j).2⟩
  exact (joint_spare f loc u B M j).symm.trans (turn_zero h _)

end FormalResearch.Discrete.Tight.Star
