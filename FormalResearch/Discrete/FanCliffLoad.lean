import FormalResearch.Discrete.FanCliffOuter

/-!
# Logarithmic equivalence of width and normalized load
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

theorem cliff_log (l : Tendsto bs atTop atTop) :
    Tendsto (fun i => log (bs i)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp l)

theorem cliff_copies (l : Tendsto bs atTop atTop)
    (p : 0 < c) (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c)) :
    Tendsto (fun i => (ds i:ℝ)) atTop atTop := by
  apply (v.pos_mul_atTop p (cliff_log l)).congr'
  filter_upwards [l.eventually_ge_atTop 2] with i b
  have j : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  exact div_mul_cancel₀ _ (log_pos j).ne'

theorem cliff_index (l : Tendsto X atTop atTop) :
    Tendsto (fun i => log (gaugeIndex (X i))/log (X i)) atTop (𝓝 1) := by
  have t := tendsto_log_atTop.comp l
  have a : Tendsto (fun i => 1+log (X i)) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_left zero_le_one) t
  have b := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp a
  have j := (b.mul ((t.const_div_atTop 1).add_const 1)).const_sub 1
  norm_num only [zero_mul,sub_zero] at j
  refine j.congr' ?_
  filter_upwards [l.eventually_gt_atTop 1] with i p
  have n := zero_lt_one.trans p
  have k := log_pos p
  have h : 0 < 1+log (X i) := by positivity
  simp only [Function.comp_apply,id_eq,gaugeIndex,log_div n.ne' h.ne']
  field_simp

theorem cliff_load (a : ℕ) (l : Tendsto bs atTop atTop) :
    Tendsto (fun i => gaugeLoad a (bs i)) atTop atTop ∧
      Tendsto (fun i => log (gaugeLoad a (bs i))/log (bs i)) atTop (𝓝 1) := by
  have h : Tendsto (fun i => (bs i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp l
  have p : (0:ℝ) < (1/2)^a := by positivity
  have t := (tendsto_const_nhds (x:=(1/2:ℝ)^a)).pos_mul_atTop p h
  refine ⟨tendsto_atTop_mono (fun i => ?_) t,?_⟩
  · rw [mul_comm];exact le_max_right _ _
  have j := ((cliff_log l).const_div_atTop (log ((1/2:ℝ)^a))).const_add 1
  rw [add_zero] at j
  refine j.congr' ?_
  filter_upwards [h.eventually_gt_atTop 1,t.eventually_ge_atTop 1] with i n b
  rw [mul_comm] at b
  rw [gaugeLoad,max_eq_right b,log_mul (zero_lt_one.trans n).ne' p.ne',
    add_div,div_self (log_pos n).ne']

end FormalResearch.Discrete.Paths.Fan
