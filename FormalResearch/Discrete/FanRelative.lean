import FormalResearch.Discrete.FanStarProfile

/-!
# Relative star asymptotics over all densities

A normalized error of order at most L_d/(d−1) works for the
correction itself. It is not necessary to bound p away from either
zero or one, or even to assume it converges.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def starChange (d : ℕ) (P : ℝ) := deficit d P / (1-deficit d P)

theorem star_error (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    0 < starChange d P ∧
    1-loss d/((d:ℝ)-1) ≤ (priceAt 1 d P-1)/starChange d P ∧
    (priceAt 1 d P-1)/starChange d P ≤ 1 := by
  obtain ⟨a,b⟩ := deficit_bounds hd hp pl
  have g := sub_pos.mpr b
  have h : 0 < starChange d P := div_pos a g
  have r := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
  obtain ⟨one,m,_⟩ := generic_price (by decide : 1 ≤ 1) hd hp pl
  have p := zero_lt_one.trans_le one
  obtain ⟨l,u⟩ := star_profile hd hp pl
  have v := mul_le_mul_of_nonneg_right l p.le
  have w := mul_le_mul_of_nonneg_right u p.le
  rw [inversePrice,inv_mul_cancel₀ p.ne'] at v w
  refine ⟨h,?_,?_⟩
  · rw [le_div_iff₀ h,starChange,← mul_div_assoc,div_le_iff₀ g]
    have z := mul_le_mul_of_nonneg_left m (div_nonneg a.le r.le)
    conv_rhs at z => rw [div_mul_eq_mul_div,mul_comm (deficit d P) (loss d),← div_mul_eq_mul_div]
    linarith only [z,w]
  rw [div_le_one h,starChange,le_div_iff₀ g]
  linarith only [v]

theorem star_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ P : ℝ, 0 < P → P < 1 →
      |(priceAt 1 d P-1)/starChange d P-1| < ε := by
  have b := loss_shift (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop 2,b.eventually_lt_const he] with d hd k P hp pl
  rw [shift,one_mul,← mul_div_assoc,mul_one] at k
  obtain ⟨_,l,u⟩ := star_error hd hp pl
  rw [abs_lt]
  constructor <;> linarith

theorem star_relative (P : ℕ → ℝ) (hp : ∀ᶠ d in atTop, 0 < P d ∧ P d < 1) :
    Tendsto (fun d => (priceAt 1 d (P d)-1)/starChange d (P d)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [star_uniform he,hp] with d g t
  rw [Real.dist_eq]
  exact g (P d) t.1 t.2

end FormalResearch.Discrete.Paths.Fan
