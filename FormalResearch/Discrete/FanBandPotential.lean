import FormalResearch.Discrete.FanBandComb

/-!
# A telescoping budget for pairs of parallel rows
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}

def bandEnvelope (x : ℝ) :=
  if x ≤ 1/4 then 1+2*x else if x ≤ 1/2 then 4/3*(1+2*x^2) else 4*x

theorem band_envelope_mono {x y : ℝ} (n : 0 ≤ x) (h : x ≤ y) :
    bandEnvelope x ≤ bandEnvelope y := by
  unfold bandEnvelope
  split_ifs <;> nlinarith

theorem band_envelope_bounds {x : ℝ} (n : 0 ≤ x) (h : x ≤ 1) :
    1 ≤ bandEnvelope x ∧ bandEnvelope x ≤ 4 := by
  constructor
  · convert band_envelope_mono (by norm_num : (0:ℝ) ≤ 0) n using 1
    norm_num [bandEnvelope]
  convert band_envelope_mono n h using 1
  norm_num [bandEnvelope]

theorem band_envelope_step {x : ℝ} (n : 0 < x) (h : x ≤ 1) :
    x⁻¹ * bandEnvelope (x^2) ≤ bandEnvelope x ∨
    4/3 * bandEnvelope (x^2) ≤ bandEnvelope x ∨
    (1-x)⁻¹ * bandEnvelope (x^2) ≤ bandEnvelope x := by
  rcases le_or_gt x (1/4) with a|a
  · right; right
    have b : x^2 ≤ 1/4 := by nlinarith
    rw [bandEnvelope,if_pos b,bandEnvelope,if_pos a,inv_mul_le_iff₀ (by linarith)]
    nlinarith
  rcases le_or_gt x (1/2) with b|b
  · right; left
    have y : x^2 ≤ 1/4 := by nlinarith
    rw [bandEnvelope,if_pos y,bandEnvelope,if_neg a.not_ge,if_pos b]
  have u : 1/4 < x^2 := by nlinarith
  rw [bandEnvelope,if_neg u.not_ge,bandEnvelope,if_neg a.not_ge,if_neg b.not_ge]
  rcases le_or_gt (x^2) (1/2) with t|t
  · right; left
    rw [if_pos t]
    have l : x ≤ 3/4 := by nlinarith
    have w : x^2 - 1/4 ≤ 5/4*(x-1/2) := by nlinarith
    have g := mul_le_mul_of_nonneg_left (show x^2+1/4 ≤ 3/4 by linarith) (sub_nonneg.mpr u.le)
    nlinarith only [w,g,b]
  left
  rw [if_neg t.not_ge,inv_mul_le_iff₀ n]
  linarith

def bandTank (P : ℝ) (s : ℕ) := if s = 1 then 4 else bandEnvelope (P^s)

theorem band_tank (hp : 0 < P) (pl : P ≤ 1) (s : ℕ) :
    1 ≤ bandTank P s ∧ bandTank P s ≤ 4 := by
  unfold bandTank
  split
  · norm_num
  exact band_envelope_bounds (pow_nonneg hp.le _) (pow_le_one₀ hp.le pl)

theorem band_tank_le (hp : 0 < P) (pl : P ≤ 1) {r : ℕ} (u : 1 ≤ r) (h : r ≤ s) :
    bandTank P s ≤ bandTank P r := by
  rcases eq_or_ne r 1 with e|e
  · simpa [e,bandTank] using (band_tank hp pl s).2
  rw [bandTank,if_neg (by omega),bandTank,if_neg e]
  exact band_envelope_mono (pow_nonneg hp.le _) (pow_le_pow_of_le_one hp.le pl h)

theorem band_pair_step (hp : 0 < P) (pl : P < 1) (u : 1 ≤ s) :
    (P^s)⁻¹ * bandTank P (2*s) ≤ bandTank P s ∨
    4/3 * bandTank P (2*s) ≤ bandTank P s ∨
    (2 ≤ s ∧ (1-P^s)⁻¹ * bandTank P (2*s) ≤ bandTank P s) := by
  rw [bandTank,if_neg (by omega : 2*s ≠ 1),mul_comm 2 s,pow_mul]
  rcases eq_or_ne s 1 with e|e
  · subst s
    rw [bandTank,if_pos rfl,pow_one]
    rcases le_or_gt P (3/4) with a|a
    · right; left
      have z := band_envelope_mono (sq_nonneg P) (by nlinarith : P^2 ≤ 3/4)
      norm_num [bandEnvelope] at z
      change bandEnvelope (P^2) ≤ 3 at z
      linarith only [z]
    left
    have h : 1/2 < P^2 := by nlinarith
    rw [bandEnvelope,if_neg (by linarith),if_neg h.not_ge,inv_mul_le_iff₀ hp]
    nlinarith
  rw [bandTank,if_neg e]
  have k : 2 ≤ s := by omega
  simpa only [k,true_and] using band_envelope_step (pow_pos hp s) (pow_le_one₀ hp.le pl.le)

end FormalResearch.Discrete.Paths.Fan
