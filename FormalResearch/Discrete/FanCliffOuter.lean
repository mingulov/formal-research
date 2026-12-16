import FormalResearch.Discrete.FanCliffValue

/-!
# Ternary and saturated bounds for both infima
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

theorem cliff_ternary (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool) :
    gaugeFactor a b d/16 ≤ cliffValue a b d o := by
  have s : 4 ≤ 2^a := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) v)
  apply cliff_lower v w k
  intro C h
  have t := (gauge_canonical v w k).1 C (phase_weaken h (by omega) le_rfl)
  linarith only [t]

theorem cliff_saturated (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool) :
    cliffValue a b d o ≤ max 1 (cuspConstant a (2^a-1)) * (b:ℝ)^a := by
  let m : ℕ := 2^a-1
  have s : 4 ≤ 2^a := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) v)
  obtain ⟨p,h,_,_⟩ := cusp_level (m:=m) (by unfold m;omega) v w rfl
  apply cliff_upper v w k o
  intro V _ size p' R f
  refine spread_enlarge ((cusp_canonical v w k rfl rfl).1 size p' R f) ?_
  exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans p) h _)
    (pow_nonneg (zero_le_one.trans p) _) (zero_le_one.trans (le_max_left _ _))

theorem cliff_above (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool)
    (m' : m+1=2^a) (p : 0 < P) (g : P < Q) (h : Q ≤ (1/2)^a)
    (n : 2*P+m*Q < 1) :
    cliffValue a b d o ≤ max 1 (ridgeConstant a (ridgeSlack m P Q)) *
      ridgeRate ((1/2)^a) P Q (gaugeIndex b) d := by
  have j := (ridge_canonical v w k m' p g h).1
  apply cliff_upper v w k o
  intro V _ size p' R f
  refine spread_enlarge (j n (by rw [← m'] at size;exact size) p' R f) ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (le_trans (by positivity) (le_max_left _ _))

theorem cliff_below (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool)
    (m' : m+1=2^a) (p : 0 < P) (g : P < Q) (h : Q ≤ (1/2)^a)
    (n : 1 < 2*P+m*Q) :
    ridgeFloor ((1/2)^a) P Q (gaugeIndex b) a d /
      max 1 (ridgeLax m a (ridgeWidth a m P Q)) ≤ cliffValue a b d o := by
  apply cliff_lower v w k
  intro C f
  have j := (ridge_canonical v w k m' p g h).2 n C (by rw [← m'] at f;exact f)
  have l := cliff_one v w k (o:=false) (C:=C) (by simp only [cliffTest,Bool.false_eq_true,↓reduceIte];exact f)
  rw [div_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)),mul_comm C]
  exact j.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans l))

end FormalResearch.Discrete.Paths.Fan
