import FormalResearch.Discrete.FanCliffLoad

/-!
# The exponents of the outer bounds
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

theorem cliff_power (l : Tendsto X atTop atTop) :
    Tendsto (fun i => X i/(X i+1)) atTop (𝓝 1) := by
  have t : Tendsto (fun i => X i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) l
  have j := (t.const_div_atTop 1).const_sub 1
  rw [sub_zero] at j
  refine j.congr' ?_
  filter_upwards [l.eventually_gt_atTop 0] with i p
  field_simp
  ring

theorem cliff_baseline (a : ℕ) (l : Tendsto bs atTop atTop)
    (w : Tendsto (fun i => (ds i:ℝ)) atTop atTop) :
    Tendsto (fun i => log (gaugeFactor a (bs i) (ds i)/16)/log (bs i)) atTop (𝓝 1) := by
  obtain ⟨p,n⟩ := cliff_load a l
  have v := ((cliff_power w).mul ((cliff_index p).mul n)).sub
    ((cliff_log l).const_div_atTop (log 16))
  norm_num only [one_mul,sub_zero] at v
  refine v.congr' ?_
  filter_upwards [p.eventually_gt_atTop 1,l.eventually_ge_atTop 2] with i x b
  have j : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  have h := zero_lt_one.trans_le (gauge_index x.le).1
  rw [gaugeFactor,log_div (rpow_pos_of_pos h _).ne' (by norm_num),log_rpow h]
  have y := log_pos j
  have z := log_pos x
  field_simp

theorem cliff_ceiling (a : ℕ) (l : Tendsto bs atTop atTop) (p : 0 < K) :
    Tendsto (fun i => log (K*(bs i:ℝ)^a)/log (bs i)) atTop (𝓝 (a:ℝ)) := by
  have v := ((cliff_log l).const_div_atTop (log K)).add_const (a:ℝ)
  rw [zero_add] at v
  refine v.congr' ?_
  filter_upwards [l.eventually_ge_atTop 2] with i b
  have j : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  rw [log_mul p.ne' (pow_pos (zero_lt_one.trans j) a).ne',log_pow,add_div,
    mul_div_cancel_right₀ _ (log_pos j).ne']

end FormalResearch.Discrete.Paths.Fan
