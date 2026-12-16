import FormalResearch.Discrete.FanDichotomyLabels

/-!
# Cutoffs and the cost of a rare binary column
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem dichotomy_cut_large (hp : 0 < P) {x : ℝ} (v : P ≤ x) (b : ℕ) :
    overlapCut (1/8) P b x :=
  (mul_le_of_le_one_right hp.le (sub_le_self _ (by positivity))).trans v

theorem dichotomy_pivot (hp : 0 < P) (a : ℕ) :
    (a:ℝ)*P^(a-1)*(1-P) ≤ 1 := by
  have v := tangent hp.le zero_le_one a
  rw [one_pow] at v
  exact v.trans (sub_le_self _ (pow_nonneg hp.le a))

theorem dichotomy_cut_low (hp : 0 < P) (pl : P ≤ 1) (ha : 1 ≤ a)
    (n : 0 ≤ β) (e : (1-β)*L+β*h = P) (u : h ≤ 1)
    (b : β ≤ (1/64)*P^a) : overlapCut (1/8) P a L := by
  have l : β ≤ 1/64 :=
    b.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hp.le pl))
  have g : P-L ≤ 2*β*(1-P) := by
    by_cases f : L ≤ P
    · linarith only [e,mul_le_mul_of_nonneg_left u n,
        mul_le_mul_of_nonneg_right l (sub_nonneg.mpr f),f]
    exact (sub_nonpos.mpr (le_of_not_ge f)).trans
      (mul_nonneg (by positivity) (sub_nonneg.mpr pl))
  have k := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr pl)
  rw [show P^a = P*P^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha]] at k
  have t : P-L ≤ P*(1/8)/a := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_left k (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_left (dichotomy_pivot hp a) hp.le,hp]
  rw [mul_div_assoc] at t
  unfold overlapCut
  linarith only [t]

theorem dichotomy_paid (hp : 0 < P) (ha : 1 ≤ a) (ab : a ≤ b)
    (n : 0 ≤ β) (z : β < 1/4) (e : (1-β)*L+β*h = P) (u : L+h ≤ 1)
    (bad : ¬ overlapCut (1/8) P b L) (c : dichotomyScore a b P ≤ K) :
    P^a ≤ 16*K*β := by
  have nb : (0:ℝ) < b := by have : 0 < b := ha.trans ab; positivity
  have f : P*(1/8)/b < P-L := by
    rw [mul_div_assoc]
    unfold overlapCut at bad
    linarith only [bad]
  have g : P-L ≤ 2*β*(1-2*P) := by
    have w := (show 0 < P*(1/8)/b by positivity).trans f
    linarith only [e,mul_le_mul_of_nonneg_left u n,mul_lt_mul_of_pos_right z w]
  have k : P ≤ 16*β*b*(1-2*P) := by
    rw [div_lt_iff₀ nb] at f
    linarith only [f,mul_le_mul_of_nonneg_left g nb.le]
  rw [show P^a = P*P^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha]]
  unfold dichotomyScore at c
  linarith only [mul_le_mul_of_nonneg_right k (pow_nonneg hp.le (a-1)),
    mul_le_mul_of_nonneg_left c n]

end FormalResearch.Discrete.Paths.Fan
