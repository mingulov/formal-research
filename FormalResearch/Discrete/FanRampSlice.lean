import FormalResearch.Discrete.FanRampTransit

/-!
# A threshold lower bound on the new low contribution

Rows that fall short of the target ratio consume at most M t^d
of the original mass. No error is charged on the other low rows.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {t A : ℝ}

theorem sliced_row (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W) (w : W ≤ 1)
    (u : ∀ z, 0 < ν.p z → fits D R z) (v : AcceptsBudget D p P W ν)
    (n : 0 ≤ t) (x : V) :
    t*(W*centerProb ν i x - highWeight (p 1) (rowMass p R) P x/P - tagWeight p P x*t^J.card)
    ≤ W * (if rowMass p R x < P then centerProb ν i x * tagRatio p R P x else 0) := by
  have g : 0 ≤ tagWeight p P x := le_min zero_le_one (div_nonneg ((p 1).nn _) hp.le)
  have f : 0 ≤ tagRatio p R P x := le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le)
  have m := mul_nonneg g (pow_nonneg n J.card)
  rw [center_prob_eq,highWeight]
  rcases le_or_gt P (rowMass p R x) with a|a
  · rw [if_pos a,if_neg (not_lt.mpr a),mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos n (sub_nonpos.mpr
      ((sub_nonpos.mpr (tag_earlier r hp h v x)).trans m))
  rw [if_neg (not_le.mpr a),if_pos a,zero_div,sub_zero]
  let μ := ν.map (fun z => z 1 i)
  rcases le_total t (tagRatio p R P x) with b|b
  · linarith only [mul_nonneg n m,mul_le_mul_of_nonneg_left b (mul_nonneg h.le (μ.nn x))]
  have z := (tag_clipped r hp h w u v x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f b _) g)
  exact (mul_nonpos_of_nonneg_of_nonpos n (sub_nonpos.mpr z)).trans
    (mul_nonneg h.le (mul_nonneg (μ.nn x) f))

theorem sliced_low (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W) (w : W ≤ 1)
    (u : ∀ z, 0 < ν.p z → fits D R z) (v : AcceptsBudget D p P W ν) (n : 0 ≤ t) :
    t*(W - surviving p R P/P - tagCount p P*t^J.card) ≤ W*lowKeep p R P i ν := by
  have g := sum_le_sum (s:=univ) (fun x _ => sliced_row r hp h w u v n x)
  simp only [← mul_sum,sum_sub_distrib,← sum_div,← sum_mul] at g
  have z : ∑ x, centerProb ν i x = 1 := by simp only [center_prob_eq,Law.total]
  rw [z,mul_one] at g
  exact g

theorem refill_transfer (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hp : 0 < P) (pl : P < 1) (h : 0 < W) (w : W ≤ 1) (e : Paths.density p R = P)
    (a : Atomic (crop D J) p R W⁻¹) (n : 0 ≤ t) (y : A = baseShare p R P)
    (lower : A ≤ instanceRetention D p R) :
    A + (1-A)*t*(W-A-tagCount p P*t^J.card) ≤ instanceRetention D p R := by
  obtain ⟨ν,u,v⟩ := a
  rw [e] at v
  obtain ⟨z,l⟩ := base_bounds hp e
  rw [← y] at z l
  rcases le_or_gt P (surviving p R P) with b|b
  · have f : A = 1 := y.trans (min_eq_left ((one_le_div hp).mpr b))
    simpa [f] using lower
  have f : A = surviving p R P/P := y.trans (min_eq_right ((div_le_one hp).mpr b.le))
  have k := sliced_low (smaller_star r g) hp h w u v n
  rw [← f] at k
  have j := restore_step r g hj hp pl h e u v z l
    (by rw [f,mul_div_cancel₀ _ hp.ne']) lower
  rw [mul_assoc (1-A)] at j ⊢
  exact (add_le_add_right (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr l)) A).trans j

end FormalResearch.Discrete.Paths.Fan
