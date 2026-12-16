import FormalResearch.Discrete.FanJumpTangent

/-!
# Monotonicity after taking a degree root

If M is the effective number of rows, (H_j/M)^(1/j) can only
increase. State the conclusion with integer powers.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}

theorem count_ge_one (p : Fin 2 → Law V) (hp : 0 < P) (pl : P ≤ 1) :
    1 ≤ tagCount p P := by
  rw [← (p 1).total]
  apply sum_le_sum
  intro v _
  refine le_min ?_ ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right ((p 1).nn v) pl))
  rw [← Law.mass_single]
  exact Law.mass_one _ _

theorem jump_power_step (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    (starMass d p R/tagCount p P)^(d+1) ≤ (starMass (d+1) p R/tagCount p P)^d := by
  let A := starMass d p R
  let B := starMass (d+1) p R
  let M := tagCount p P
  have x : 0 < A := (single_price hd hp pl e).1
  have y : 0 < B := (single_price (by omega : 2 ≤ d+1) hp pl e).1
  have m : 0 < M := zero_lt_one.trans_le (count_ge_one p hp pl.le)
  have f := jump_line hd hp pl e (div_pos y x).le
  change ((d:ℝ)+1)*(B/A)*A ≤ (d:ℝ)*B + (B/A)^(d+1)*M at f
  rw [mul_assoc,div_mul_cancel₀ _ x.ne'] at f
  have g : B ≤ (B/A)^(d+1)*M := by linarith only [f]
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos x _),pow_succ B,mul_right_comm] at g
  have u : A^(d+1) ≤ B^d*M := by
    apply le_of_mul_le_mul_right _ y
    linarith only [g]
  change (A/M)^(d+1) ≤ (B/M)^d
  rw [div_pow,div_pow,div_le_div_iff₀ (pow_pos m _) (pow_pos m _),pow_succ M,mul_comm (M^d),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right u (pow_pos m _).le

theorem jump_root (hd : 2 ≤ d) (hk : d ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    (starMass d p R/tagCount p P)^k ≤ (starMass k p R/tagCount p P)^d := by
  let f (t : ℕ) := starMass t p R/tagCount p P
  have z (t : ℕ) (g : d ≤ t) : 0 ≤ f t :=
    div_nonneg (single_price (hd.trans g) hp pl e).1.le
      (zero_le_one.trans (count_ge_one p hp pl.le))
  change f d ^ k ≤ f k ^ d
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    have g : f k ^ (k+1) ≤ f (k+1) ^ k := jump_power_step (hd.trans h) hp pl e
    apply (pow_le_pow_iff_left₀ (pow_nonneg (z _ le_rfl) _)
      (pow_nonneg (z _ (by omega)) _) (by omega : k ≠ 0)).mp
    rw [← pow_mul,mul_comm (k+1),pow_mul,← pow_mul (f (k+1)),mul_comm d k,pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (z _ le_rfl) k) ih (k+1)).trans ?_
    rw [← pow_mul,mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (z _ h) _) g d

end FormalResearch.Discrete.Paths.Fan
