import FormalResearch.Discrete.FanTwoWeights

/-!
# Weighted column moments

Dropping some earlier constraints changes the power as well as
the support. Compare the shortened moment with the full one using
a pointwise interpolation inequality.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


theorem power_mix (hx : 0 ≤ x) (h : k ≤ s) :
    (s:ℝ)*(x^k-1) ≤ k*(x^s-1) := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ s h ih =>
    have g : x^(k-1)*(x-1) ≤ x^s*(x-1) := by
      rcases le_total x 1 with a|a
      · exact mul_le_mul_of_nonpos_right (pow_le_pow_of_le_one hx a (by omega)) (by linarith)
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a (by omega)) (by linarith)
    have z := tangent hx zero_le_one k
    rw [one_pow] at z
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,z,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg k)]

variable (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)

def normalized (y : V) := column p R y / Paths.density p R
def front (s : ℕ) (y : V) := modest s (Paths.density p R) (column p R y)
def rear (s d : ℕ) (y : V) := boosted s d (Paths.density p R) (column p R y)
def anchored (s k : ℕ) := (p 0).av (fun y => front p R s y * normalized p R y ^ k)

variable {p R}

theorem anchoring (s : ℕ) (hp : 0 < Paths.density p R) : 1 ≤ anchored p R s s := by
  have g : (p 0).av (normalized p R) = 1 := by
    unfold normalized Law.av
    rw [← div_self hp.ne',← column_mean p R]
    simp only [← mul_div_assoc,← sum_div,Law.av]
  have z : (p 0).av (fun y => 1+s*(normalized p R y-1)) ≤ anchored p R s s :=
    Law.av_le _ fun _ => modest_tangent s hp (Law.mass_nonneg _ _)
  rw [Law.av_add,Law.av_const,Law.av_scale,Law.av_sub,g,Law.av_const] at z
  simpa using z

theorem short_anchor (hs : 2 ≤ s) (h : k ≤ s) (hp : 0 < Paths.density p R) :
    anchored p R s k ≤ anchored p R s s := by
  let v := front p R s
  let f (n : ℕ) (y : V) := v y * normalized p R y ^ n
  have g : (p 0).av v ≤ 1 := Law.av_bound _ fun y => (modest_spec s hp (column p R y)).2
  have u := anchoring s hp
  have a : (p 0).av (fun y => (s:ℝ)*(f k y - v y)) ≤
      (p 0).av (fun y => (k:ℝ)*(f s y - v y)) := by
    apply Law.av_le
    intro y
    have z := power_mix (x:=normalized p R y) (div_nonneg (Law.mass_nonneg _ _) hp.le) h
    have b : 0 ≤ v y := (modest_spec s hp (column p R y)).1.le
    unfold f
    linarith only [mul_le_mul_of_nonneg_left z b]
  rw [Law.av_scale,Law.av_scale,Law.av_sub,Law.av_sub] at a
  change (s:ℝ)*(anchored p R s k - _) ≤ (k:ℝ)*(anchored p R s s - _) at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ))
  have b := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ s by exact_mod_cast h) (sub_nonneg.mpr (g.trans u))
  linarith only [a,b]

end FormalResearch.Discrete.Paths.Fan
