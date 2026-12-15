import FormalResearch.Discrete.FanStepAverage

/-!
# An explicit sufficient window for all neighboring comparisons

The two inequalities are monotone in the starting degree d,
so the same condition handles the entire remaining tail.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x : ℝ} {d k : ℕ}

def stepRoom (x : ℝ) (d : ℕ) :=
  widthQ x^d < 1/2 ∧ 1 + 3*x*widthQ x^d < (d:ℝ)/x^2

def stepGain (x : ℝ) (d : ℕ) :=
  (x-1)*widthQ x^d*(1-widthQ x)/(1+(x-1)*widthQ x^(d+1))

theorem step_gain_pos (v : 2 ≤ x) (d : ℕ) : 0 < stepGain x d := by
  have t := (width_log v).1
  have b := sub_pos.mpr (width_range (by linarith : 1 ≤ x)).2.1
  have a : 0 < x-1 := by linarith
  unfold stepGain
  positivity

theorem step_room_mono (v : 2 ≤ x) (r : stepRoom x d) (k₀ : d ≤ k) : stepRoom x k := by
  obtain ⟨q,u,_⟩ := width_range (by linarith : 1 ≤ x)
  have f := pow_le_pow_of_le_one q u.le k₀
  refine ⟨f.trans_lt r.1,lt_of_le_of_lt ?_ (r.2.trans_le
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr k₀) (sq_nonneg _)))⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left f (by linarith)) _

theorem step_unclipped (v : 2 ≤ x) (r : stepRoom x d) :
    widthBound x d = 1+(x-1)*widthQ x^d := by
  have n : 0 < x := by linarith
  have p := mul_pos n (show 0 < x-1 by linarith)
  apply min_eq_right
  unfold widthTop
  field_simp
  linarith only [mul_lt_mul_of_pos_left r.1 p,
    mul_le_mul_of_nonneg_left v (show 0 ≤ x-1 by linarith)]

theorem step_gain_identity (v : 2 ≤ x) (r : stepRoom x d) :
    1+stepGain x d = widthBound x d / widthBound x (d+1) := by
  rw [step_unclipped v r,step_unclipped v (step_room_mono v r (Nat.le_succ d))]
  have t := (width_log v).1
  have n : 0 < x-1 := by linarith
  unfold stepGain
  rw [pow_succ]
  field_simp
  ring

theorem step_room_eventually {N : ℕ → ℝ} {D : ℕ → ℕ}
    (l : Tendsto N atTop atTop)
    (u : Tendsto (fun n => (D n:ℝ)/(N n)^2 - log (N n)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, stepRoom (N n) (D n) := by
  have g := width_power_limit l u
  have f : Tendsto (fun n => (D n:ℝ)/(N n)^2) atTop atTop :=
    (u.add_atTop (tendsto_log_atTop.comp l)).congr (fun n => by
      simp only [Function.comp_apply,sub_add_cancel])
  have t : Tendsto (fun n => widthQ (N n)^D n) atTop (𝓝 0) := by
    refine (g.div_atTop l).congr' ?_
    filter_upwards [l.eventually_gt_atTop 0] with n p
    exact mul_div_cancel_left₀ _ p.ne'
  filter_upwards [t.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    g.eventually_lt_const (lt_add_one (exp (-x))),
    f.eventually_gt_atTop (1+3*(exp (-x)+1))] with i a b c
  exact ⟨a,by linarith only [b,c]⟩

end FormalResearch.Discrete.Paths.Fan
