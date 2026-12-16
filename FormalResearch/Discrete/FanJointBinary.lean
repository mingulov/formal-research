import FormalResearch.Discrete.FanJointFlags

/-!
# Realization of all full-row signals

The scale-one region has a precise cutoff on the low ratio.
Below scale one the intercept, scale and ratio fix the density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

theorem joint_calibrate (g : JointSignal a b q) (y : b = 1 → q ≤ 1-a^2) :
    ∃ P : ℝ, 0 < P ∧ P < 1 ∧ a*P+(1-a*P)*(P*q) = P ∧
      min 1 ((1-a*P)/P) = b := by
  let P := (q-(1-a))/(a*q)
  have f := mul_pos g.base g.pos
  have n : 0 < P := div_pos (sub_pos.mpr g.ratio) f
  have t : P < 1 := (div_lt_one f).mpr
    (by linarith only [mul_pos (sub_pos.mpr g.base_lt) (sub_pos.mpr g.small)])
  have h : (1-a*P)*q = 1-a := by
    have r : P*(a*q) = q-(1-a) := div_mul_cancel₀ _ f.ne'
    linarith only [r]
  refine ⟨P,n,t,?_,?_⟩
  · linarith only [congrArg (fun z : ℝ => z*P) h]
  rcases g.cap.eq_or_lt with l|l
  · rw [l]
    apply min_eq_left
    rw [one_le_div n]
    apply le_of_mul_le_mul_left _ f
    linarith only [y l,congrArg (fun z : ℝ => z*(1+a)) h]
  have s := (g.valid l).2
  have z : (1-a*P)/P = b := by
    rw [div_eq_iff n.ne']
    apply mul_right_cancel₀ f.ne'
    linarith only [s,congrArg (fun z : ℝ => z*(a+b)) h]
  rw [z,min_eq_right l.le]

theorem joint_or_curve (g : JointSignal a b q) (y : b = 1 → q ≤ 1-a^2) :
    ∃ p : Fin 2 → Law Bool, 0 < Paths.density p binary ∧
      Paths.density p binary < 1 ∧ ∀ j, 2 ≤ j → starMass j p binary = min 1 (a+b*q^j) := by
  obtain ⟨P,n,l,h,w⟩ := joint_calibrate g y
  have z : a*P < 1 := (mul_lt_of_lt_one_left n g.base_lt).trans l
  have r : P*q < 1 := (mul_lt_of_lt_one_right n g.small).trans l
  let α := coin (a*P) (mul_pos g.base n).le z.le
  let β := coin (P*q) (mul_pos n g.pos).le r.le
  let p := sides α β
  have e : Paths.density p binary = P := by
    unfold p α β
    rw [side_density,coin_density]
    exact h
  have f : universalShare P q = a*P := by
    rw [universalShare,div_eq_iff (sub_pos.mpr r).ne']
    linarith only [h]
  refine ⟨p,n.trans_eq e.symm,e.trans_lt l,?_⟩
  intro j hj
  have c : pointPrice (starCopies 1 j) p binary =
      (forestValue (starCopies 1 j) P q)⁻¹ := by
    apply pointPrice_eq
    intro C
    exact forest_binary_iff (copies_forest _ _) n l ⟨g.pos.le,g.small.le⟩
      (show α.p true = universalShare P q from f.symm) (show β.p true = P*q from rfl) e
  rw [(single_price hj n l e).2.1,inv_inj,forestValue,Fintype.prod_sum_type] at c
  have o : orValue 0 P q = 1 := by simp [orValue]
  simp only [copies_active,copies_dummy,card_empty,o,prod_const_one,mul_one,
    prod_const,card_univ,Fintype.card_fin,pow_one] at c
  rw [c,orValue,if_pos hj,orCost,f,mul_div_cancel_right₀ _ n.ne']
  rw [← w,min_mul_of_nonneg _ _ (pow_nonneg g.pos.le _),one_mul]

end FormalResearch.Discrete.Paths.Fan
