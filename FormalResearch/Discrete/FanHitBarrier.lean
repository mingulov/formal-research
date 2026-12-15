import FormalResearch.Discrete.FanSoftWindow

/-!
# A barrier for every single-hit test

If the positive jump is at least the threshold then the
probability of no hit is at least one quarter for every s ≥ 2.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem miss_quarter (hs : 2 ≤ s) : (1:ℝ)/4 ≤ (1-1/(s:ℝ))^s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have n : (2:ℝ) ≤ k := by exact_mod_cast h
    have p : 0 < (k:ℝ) := by linarith
    have g : 0 < (k:ℝ)^2-1 := by nlinarith
    let a := 1-1/(k:ℝ)
    let b := 1-1/((k:ℝ)+1)
    let c := 1/((k:ℝ)^2-1)
    have ap : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith : (1:ℝ) ≤ k) |>.trans_eq (by norm_num))
    have bp : 0 < b := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    have cp : 0 < c := by unfold c; positivity
    have t : b*(1+(k:ℝ)*c) ≥ 1 := by
      have u : 1/(k:ℝ) ≤ k*c := by
        unfold c
        rw [← mul_div_assoc,div_le_div_iff₀ p g]
        nlinarith
      have v : b*(1+1/(k:ℝ)) = 1 := by unfold b; field_simp; ring
      exact v.ge.trans (mul_le_mul_of_nonneg_left (add_le_add_right u _) bp.le)
    have z := t.trans (mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (show -2 ≤ c by linarith) k) bp.le)
    have e : a*(1+c) = b := by unfold a b c; field_simp; ring
    rw [Nat.cast_succ,pow_succ']
    change _ ≤ b*b^k
    refine ih.trans ?_
    have y := mul_le_mul_of_nonneg_right z (pow_nonneg ap k)
    rw [one_mul,mul_assoc,← mul_pow,mul_comm (1+c),e] at y
    exact y

theorem single_hit_barrier (hs : 2 ≤ s) (h : 0 < L) (g : L ≤ x) :
    1/4 ≤ oneHit s L x := by
  let b := L/(s*x)
  have sp : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have u := h.trans_le g
  have n : 0 ≤ b := by unfold b; positivity
  have l : b ≤ 1/(s:ℝ) := by
    unfold b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have z : 0 ≤ 1-1/(s:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr sp)
  have v := sub_le_sub_left l 1
  have y := pow_le_pow_left₀ (z.trans v)
    (le_add_of_nonneg_right (show 0 ≤ b*exp (-x) by positivity)) s
  refine ((miss_quarter hs).trans (pow_le_pow_left₀ z v s)).trans ?_
  change (1-b)^s ≤ exp L*(1-b+b*exp (-x))^s - (exp L-1)*(1-b)^s
  linarith only [mul_le_mul_of_nonneg_left y (exp_pos L).le]

end FormalResearch.Discrete.Paths.Fan
