import FormalResearch.Discrete.FanSaddleBoot

/-!
# Controlling the full normalized width outside the sparse regime
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

theorem saddle_index (p : 1 ≤ x) (q : x ≤ t) :
    gaugeIndex x ≤ gaugeIndex t := by
  have j := zero_lt_one.trans_le p
  have k := j.trans_le q
  have h := log_nonneg p
  have i := log_nonneg (p.trans q)
  have v := log_le_sub_one_of_pos (div_pos k j)
  rw [log_div k.ne' j.ne'] at v
  have l := mul_le_mul_of_nonneg_right v j.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ j.ne'] at l
  rw [gaugeIndex,gaugeIndex,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [l,mul_le_mul_of_nonneg_right q h]

theorem saddle_load (m' : m+1=2^a) (p : 1 ≤ b) :
    gaugeIndex b ≤ (m+1)*gaugeIndex (gaugeLoad a b) := by
  let t := gaugeLoad a b
  have j : 1 ≤ t := le_max_left _ _
  have n : t ≤ (b:ℝ) := max_le (by exact_mod_cast p)
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have g : (b:ℝ) ≤ (m+1)*t := by
    have l : (b:ℝ)*(1/2)^a ≤ t := le_max_right _ _
    linarith only [congrArg (fun x : ℝ => b*x) (cusp_power _ m'),
      mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ m+1)]
  have h := log_nonneg j
  change gaugeIndex b ≤ (m+1)*gaugeIndex t
  rw [gaugeIndex,gaugeIndex,← mul_div_assoc]
  exact div_le_div₀ (by exact mul_nonneg (by positivity) (zero_le_one.trans j)) g (by linarith only [h])
    (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le j) n))

theorem saddle_dense (m' : m+1=2^a) (p : 1 ≤ b) (q : 1 ≤ d)
    (f : gaugeFactor a b d ≤ C) (h : ¬slateSparse a b d) :
    gaugeIndex b ≤ 4*(m+1)*rimK (m+2)*C := by
  obtain ⟨s,n,c,_⟩ := gauge_enough a b q
  have w := slate_scale q n c
  have l : s ≤ 4*rimK (m+2) := by
    by_contra! g
    apply h
    unfold slateSparse
    rw [← m',← w,c,← pow_succ]
    have j := rim_k (show 2 ≤ m+2 by omega)
    exact pow_le_pow_left₀ (by linarith only [j]) g.le _
  have y := zero_lt_one.trans_le n
  have i : 0 ≤ C := le_trans (by rw [c];positivity) f
  have a' := mul_le_mul f l y.le i
  linarith only [saddle_load m' p,congrArg (fun z => (m+1:ℝ)*z) w,
    mul_le_mul_of_nonneg_left a' (by positivity : (0:ℝ) ≤ m+1)]

end FormalResearch.Discrete.Paths.Fan
