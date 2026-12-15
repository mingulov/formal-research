import FormalResearch.Discrete.FanScarcity

/-!
# The sublogarithmic window

For any fixed small tolerance, loss d eventually absorbs every
constant to the power s(d) when s(d) is little-oh of log d.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


theorem loss_tiny : Tendsto (fun d : ℕ => loss d / d) atTop (𝓝 0) := by
  have a : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (growth.div_atTop a).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have p : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have f := log_pos p
  field_simp

theorem log_loss : Tendsto (fun d : ℕ => log (loss d)/log d) atTop (𝓝 1) := by
  have a : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun d : ℕ => log (log d)/log d) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp a
  have g := (((growth.log one_ne_zero).div_atTop a).sub b).add_const 1
  norm_num only [sub_zero,zero_add] at g
  refine g.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have p : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have f := log_pos p
  have u := zero_lt_one.trans_le (loss_ge hd)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul u.ne' f.ne']
  field_simp
  ring

theorem loss_window (s : ℕ → ℕ) {η : ℝ} (hη : 0 < η)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0)) :
    ∀ᶠ d in atTop, 2 * retained d ≤ η*(η^3)^s d := by
  have a : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b := (a.const_div_atTop (log 2-log η)).sub (thin.mul_const (log (η^3)))
  rw [zero_mul,sub_zero] at b
  filter_upwards [eventually_ge_atTop 2,b.eventually_lt log_loss zero_lt_one] with d hd v
  have p : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have f := log_pos p
  have u := (retained_spec hd).1
  have z : ((log 2-log η) - s d * log (η^3)) / log d ≤ log (loss d)/log d := by
    rw [sub_div,mul_div_right_comm]
    exact v.le
  rw [div_le_div_iff_of_pos_right f,loss,Real.log_inv] at z
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) u.ne',Real.log_mul hη.ne' (by positivity),Real.log_pow]
  linarith only [z]

theorem loss_shift {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d : ℕ => loss d * shift η d) atTop (𝓝 0) := by
  have a : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have w := (a.const_div_atTop 1).const_sub 1
  rw [sub_zero] at w
  have v := loss_tiny.div (w.const_mul η) (by positivity)
  rw [zero_div] at v
  refine v.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have p : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have g := sub_pos.mpr p
  rw [Pi.div_apply,shift,show (1-1/(d:ℝ)) = (d-1)/d by field_simp]
  field_simp

theorem loss_width (s : ℕ → ℕ)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0)) :
    Tendsto (fun d => loss d * s d / d) atTop (𝓝 0) := by
  have g := growth.mul thin
  rw [mul_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have p : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have f := log_pos p
  field_simp

end FormalResearch.Discrete.Paths.Fan
