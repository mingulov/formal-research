import FormalResearch.Discrete.FanCliffZero

/-!
# The sharp saturation scale has full width exponent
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

theorem cliff_scaled (l : Tendsto bs atTop atTop) (p : 0 < K) :
    Tendsto (fun i => log (gaugeIndex (max 1 ((bs i:ℝ)/K)))/log (bs i))
      atTop (𝓝 1) := by
  let X := fun i => max 1 ((bs i:ℝ)/K)
  have h : Tendsto (fun i => (bs i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp l
  have y : Tendsto (fun i => (bs i:ℝ)/K) atTop atTop :=
    h.atTop_div_const p
  have t : Tendsto X atTop atTop := tendsto_atTop_mono (fun i => le_max_right _ _) y
  have j := (cliff_index t).mul (((cliff_log l).const_div_atTop (log K)).const_sub 1)
  rw [sub_zero,mul_one] at j
  refine j.congr' ?_
  filter_upwards [h.eventually_gt_atTop 1,y.eventually_gt_atTop 1] with i b g
  have k := log_pos b
  have n : 1 < X i := g.trans_le (le_max_right _ _)
  have z : 1-log K/log (bs i)=log (X i)/log (bs i) := by
    unfold X
    rw [max_eq_right g.le,log_div (zero_lt_one.trans b).ne' p.ne',sub_div,div_self k.ne']
  rw [z,← mul_div_assoc,div_mul_cancel₀ _ (log_pos n).ne']

theorem cliff_terminal (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool)
    (e : m=2^a-1) (t : L=cuspLevel a b m)
    (h : (2*(m:ℝ)+3)*a*log (b:ℝ) ≤ d) :
    L^a/(3*m+2) ≤ cliffValue a b d o := by
  have s : 4 ≤ 2^a := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) v)
  obtain ⟨p,c,_,_⟩ := cusp_level (m:=m) (by omega) v w t
  have j := (cusp_canonical v w k e t).2
    ((mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le p) c) (by positivity)).trans h)
  apply cliff_lower v w k
  intro C f
  rw [div_le_iff₀ (by positivity),mul_comm C]
  exact j C f

end FormalResearch.Discrete.Paths.Fan
