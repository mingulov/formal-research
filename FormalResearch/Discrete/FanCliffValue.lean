import FormalResearch.Discrete.FanRidgeCanonical

/-!
# Two optimal factors on the same pattern family
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t τ σ ρ ε s x y z c : ℝ} {o : Bool}
variable {bs ds : ℕ → ℕ} {X Y : ℕ → ℝ}

/-- The flag distinguishes the two optimization problems:
false permits arbitrary laws, true requires products. -/
def cliffTest (a b d : ℕ) (o : Bool) (C : ℝ) :=
  if o then SpreadAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C
  else FiniteAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C

def cliffValue (a b d : ℕ) (o : Bool) := sInf {C | cliffTest a b d o C}

theorem cliff_take (o : Bool)
    (h : SpreadAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C) :
    cliffTest a b d o C := by
  unfold cliffTest
  split
  · exact h
  exact fun size p R e => spread_atomic (h size p R e)

theorem cliff_any (h : cliffTest a b d o C) :
    FiniteAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C := by
  unfold cliffTest at h
  split at h
  · exact fun size p R e => spread_atomic (h size p R e)
  exact h

theorem cliff_one (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (h : cliffTest a b d o C) :
    1 ≤ C := by
  have s : 4 ≤ 2^a := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) v)
  exact gauge_one (cluster_shape k (Nat.sub_le_sub_right w 1))
    (phase_weaken (cliff_any h) (by omega) le_rfl)

theorem cliff_exists (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool) :
    {C | cliffTest a b d o C}.Nonempty :=
  ⟨_,cliff_take o (cusp_canonical v w k rfl rfl).1⟩

theorem cliff_upper (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool)
    (h : SpreadAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C) :
    cliffValue a b d o ≤ C := by
  refine csInf_le ⟨1,fun _ g => cliff_one v w k g⟩ (cliff_take o h)

theorem cliff_lower (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool)
    (h : ∀ C, FiniteAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C → x ≤ C) :
    x ≤ cliffValue a b d o :=
  le_csInf (cliff_exists v w k o) fun c g => h c (cliff_any g)

theorem cliff_positive (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool) :
    0 < cliffValue a b d o :=
  zero_lt_one.trans_le (le_csInf (cliff_exists v w k o) fun _ g => cliff_one v w k g)

end FormalResearch.Discrete.Paths.Fan
