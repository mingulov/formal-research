import FormalResearch.Discrete.FanPermitSizes

/-!
# The hub product is optimized at two letters
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law Bool} {s : ℝ}

theorem permit_hub_tangent (ha : 2 ≤ a) (l : s < 1) :
    (1-s)^(a-1)*((a:ℝ)*s) ≤ (1-1/(a:ℝ))^(a-1) := by
  have n : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have p : (0:ℝ) < a := by positivity
  have v : 0 < 1-1/(a:ℝ) := sub_pos.mpr ((div_lt_one p).mpr n)
  have b := sub_pos.mpr l
  let z := (1-1/(a:ℝ))/(1-s)
  have zp : 0 < z := div_pos v b
  have w := one_add_mul_le_pow (by linarith : -2 ≤ z-1) (a-1)
  rw [add_sub_cancel, Nat.cast_sub (by omega),Nat.cast_one] at w
  rw [mul_comm,← le_div_iff₀ (pow_pos b _),← div_pow]
  refine le_trans ?_ w
  have g : ((1+((a:ℝ)-1)*(z-1))-(a:ℝ)*s) * (a*(1-s)) = (a*s-1)^2 := by
    unfold z
    field_simp
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (g.symm ▸ sq_nonneg _) (by positivity))

theorem permit_inv (ha : 2 ≤ a) : (1-1/(a:ℝ))^(a-1) ≤ 1/2 := by
  have n : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have p : (0:ℝ) < a := by positivity
  have v : 0 < 1-1/(a:ℝ) := sub_pos.mpr ((div_lt_one p).mpr n)
  have b : 0 < (a:ℝ)-1 := by linarith
  have t := one_add_mul_le_pow (by linarith [show (0:ℝ) < 1/(a-1) by positivity] :
    -2 ≤ (1:ℝ)/(a-1)) (a-1)
  have g : 1+1/((a:ℝ)-1) = (1-1/(a:ℝ))⁻¹ := by field_simp; ring
  rw [Nat.cast_sub (by omega),Nat.cast_one,mul_div_cancel₀ _ b.ne',g,inv_pow,
    ← one_div,le_div_iff₀ (pow_pos v _)] at t
  linarith only [t]

theorem permit_tuned_interval (ha : 2 ≤ a) (h : permitTuned a q P) :
    0 < P ∧ 0 < q.p true ∧ P ≤ q.p true ∧ 0 < 1-1/(a:ℝ) ∧ 1-1/(a:ℝ) ≤ P := by
  have n : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have p : (0:ℝ) < a := by positivity
  have v : 0 < 1-1/(a:ℝ) := sub_pos.mpr ((div_lt_one p).mpr n)
  have hp := (show (0:ℝ) < 1/2 by norm_num).trans_le h.1
  have w : P ≤ q.p true := h.2.1.trans_le (mul_le_of_le_one_right (q.nn _) (by
    exact sub_le_self _ (by positivity)))
  refine ⟨hp,hp.trans_le w,w,v,?_⟩
  apply le_of_not_gt
  intro l
  have g := pow_lt_pow_left₀ l hp.le (show a-1 ≠ 0 by omega)
  have e := mul_lt_mul_of_pos_right (g.trans_le (permit_inv ha)) hp
  rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ a by omega)] at e
  linarith only [h.2.2,e]

end FormalResearch.Discrete.Paths.Fan
