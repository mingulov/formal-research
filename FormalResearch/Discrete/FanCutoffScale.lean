import FormalResearch.Discrete.FanCutoffSmall

/-!
# Before the first obstruction every deficient row has at most three entries
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u : ℕ}

/-! ### A reversed Bernoulli estimate and monotonicity of the density switch -/
section Threshold

theorem cut_bernoulli (a : ℕ) (x : ℝ) (h : 0 ≤ x) :
    (1+x)^a * (1-(a:ℝ)*x) ≤ 1 := by
  have t : 0 < 1+x := by positivity
  have r : 0 < (1+x)⁻¹ := by positivity
  have u : -x ≤ (1+x)⁻¹-1 := by
    have v : 1-x ≤ (1+x)⁻¹ := by
      rw [← one_div,le_div_iff₀ t]
      linarith only [sq_nonneg x]
    linarith only [v]
  have b := one_add_mul_le_pow (show -2 ≤ (1+x)⁻¹-1 by linarith only [r]) a
  rw [add_sub_cancel,inv_pow,← one_div ((1+x)^a)] at b
  rw [mul_comm,← le_div_iff₀ (pow_pos t _)]
  linarith only [b,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) a)]

theorem cut_compare (pl : P < 1) (wp : 2*P-1 < P^(a+1))
    (q : 0 ≤ Q) (ql : Q < 1) (wq : Q^(a+1) ≤ 2*Q-1) : P < Q := by
  by_contra! g
  have s : brushGeom (a+1) Q ≤ brushGeom (a+1) P :=
    sum_le_sum fun i _ => pow_le_pow_left₀ q g i
  have t : 2 ≤ brushGeom (a+1) Q := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ql)
    rw [brush_geom_eq]
    linarith only [wq]
  have f := mul_le_mul_of_nonneg_right (t.trans s) (sub_nonneg.mpr pl.le)
  rw [brush_geom_eq] at f
  linarith only [f,wp]

theorem cut_power_three (v : 4 ≤ a) : 3*a ≤ 2^a := by
  induction a, v using Nat.le_induction with
  | base => decide
  | succ a u i => rw [pow_succ]; omega

end Threshold

/-! ### Before the first obstruction every deficient row has at most three entries -/
section Scale

theorem cut_test (v : 3 ≤ a) :
    ∃ Q : ℝ, 0 ≤ Q ∧ Q < 1 ∧ Q^(a+1) ≤ 2*Q-1 ∧ (2*Q)^a ≤ 4/3 := by
  rcases eq_or_lt_of_le v with z|w
  · subst a
    refine ⟨109/200,?_⟩
    norm_num
  have d : (4:ℝ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
  have n : 0 < (a:ℝ) := by linarith only [d]
  let x := 1/(4*(a:ℝ))
  have xp : 0 < x := by unfold x; positivity
  have xl : x ≤ 1/16 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith only [d]
  let Q := (1+x)/2
  have t : 0 ≤ Q := by unfold Q; positivity
  have l : Q ≤ 9/16 := by unfold Q; linarith only [xl]
  have m : (a:ℝ)*x = 1/4 := by unfold x; field_simp
  have b := cut_bernoulli a x xp.le
  rw [m] at b
  have f : (2*Q)^a ≤ 4/3 := by
    rw [show 2*Q=1+x by unfold Q;ring]
    linarith only [b]
  refine ⟨Q,t,by linarith only [l],?_,f⟩
  have g := mul_le_mul f l t (by norm_num : (0:ℝ) ≤ 4/3)
  rw [mul_pow,mul_assoc,← pow_succ] at g
  have r := mul_le_mul_of_nonneg_right
    (by exact_mod_cast cut_power_three w : 3*(a:ℝ) ≤ 2^a) xp.le
  rw [mul_assoc,m] at r
  rw [show 2*Q-1=x by unfold Q;ring]
  exact le_of_mul_le_mul_left (by linarith only [g,r]) (by positivity : (0:ℝ)<2^a)

theorem cut_scale (v : 3 ≤ a) (hp : 0 < P) (pl : P < 1)
    (w : 2*P-1 < P^(a+1)) (g : n < 3*2^a) : (n:ℝ)*P^a < 4 := by
  obtain ⟨Q,q,l,z,b⟩ := cut_test v
  have t := (pow_le_pow_left₀ hp.le (cut_compare pl w q l z).le a)
  rw [mul_pow] at b
  have d := mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^a)
  have f := mul_lt_mul_of_pos_right (by exact_mod_cast g : (n:ℝ)<3*2^a) (pow_pos hp a)
  linarith only [f,d,b]

end Scale

end FormalResearch.Discrete.Paths.Fan
