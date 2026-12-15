import FormalResearch.Discrete.FanJointFormula

/-!
# The complete nonflat binary response curve

If even one degree has nonunit cost, all prices are obtained by
clipping one exponential sequence. The scale need not be one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

structure JointCurve (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (a b q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1
  scale : 0 < b
  cap : b ≤ 1
  slack : 1-a ≤ b*q
  floor : ∀ j, 2 ≤ j → duoCurve j q < starMass j p R
  exact : ∀ j, 2 ≤ j → starMass j p R = min 1 (a+b*q^j)

theorem joint_low (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (t : Fintype.card V ≤ 2) (z : starMass d p R < 1) :
    ∃ i : V, 0 < rowMass p R i ∧ rowMass p R i < P ∧ ∀ v, v ≠ i → P ≤ rowMass p R v := by
  obtain ⟨i,g⟩ := duo_row e t
  let q := tagRatio p R P i
  have n : 0 ≤ q := wide_nonneg p R hp _
  have l : q ≤ 1 := min_le_left _ _
  have f := ((boundary_trap d hp pl n l).1.trans (duo_floor hd hp pl e g)).trans_lt z
  rw [boundaryFactor,if_pos hd] at f
  have w : 0 < q := by
    refine lt_of_le_of_ne n ?_
    intro u
    rw [← u,zero_pow (by omega : d ≠ 0)] at f
    linarith
  have h : q < 1 := by
    refine lt_of_le_of_ne l ?_
    intro u
    rw [u,one_pow] at f
    linarith
  have o : 0 < rowMass p R i/P := w.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hp,zero_mul] at o
  refine ⟨i,o,?_,g⟩
  exact (div_lt_one hp).mp ((min_lt_iff.mp h).resolve_left (lt_irrefl _))

theorem joint_shape (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (t : Fintype.card V ≤ 2) (z : starMass d p R < 1) :
    ∃ i j q, i ≠ j ∧ P*q = rowMass p R i ∧ P ≤ rowMass p R j ∧
      0 < (p 1).p j ∧ JointCurve p R (tagWeight p P j) (tagWeight p P i) q := by
  obtain ⟨i,n,g,y⟩ := joint_low hd hp pl e t z
  obtain ⟨j,u,w,_⟩ := surviving_row e
  have l : i ≠ j := fun r => g.not_ge (r ▸ w)
  let a := tagWeight p P j
  let b := tagWeight p P i
  let q := rowMass p R i/P
  have v : 0 < q := div_pos n hp
  have c : q < 1 := (div_lt_one hp).mpr g
  have f : tagRatio p R P i = q := min_eq_right c.le
  have m := joint_weight t l p
  have s := joint_mean t l e
  have k : (p 1).p i ≤ b := by
    refine le_min (by linarith) ?_
    exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right ((p 1).nn _) pl.le)
  have so (r : ℕ) (hr : 2 ≤ r) : starMass r p R = min 1 (a+b*q^r) := by
    have eq : starMass r p R = min 1 (∑ v, tagBill p R P r v) := by
      rcases joint_support t n (g.trans_le w) with h|h
      · exact joint_full hr hp pl e t l g (by simp [rowMass,Law.mass,h,Law.av_const])
      exact joint_identity hr hp pl e t l h
    rw [eq,joint_sum t l,tagBill,tagBill,f,show tagRatio p R P j = 1 from
      min_eq_left ((one_le_div hp).mpr w),one_pow,mul_one,add_comm]
  have h : 1-a ≤ b*q := by
    change 1-min _ _ ≤ _
    rcases le_total 1 ((p 1).p j/P) with a₀|a₀
    · rw [min_eq_left a₀,sub_self]
      exact mul_nonneg (((p 1).nn i).trans k) v.le
    rw [min_eq_right a₀]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k v.le)
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hp.ne',mul_left_comm P,
      show P*q = rowMass p R i from mul_div_cancel₀ _ hp.ne']
    have o : rowMass p R j ≤ 1 := Law.mass_one _ _
    linarith only [s,mul_le_of_le_one_right u.le o]
  have b₀ : 0 < b := by
    refine lt_of_le_of_ne (((p 1).nn i).trans k) ?_
    intro e₀
    rw [← e₀,zero_mul] at h
    rw [so d hd,← e₀,zero_mul,add_zero,min_eq_left (by linarith : 1 ≤ a)] at z
    exact lt_irrefl _ z
  refine ⟨i,j,q,l,mul_div_cancel₀ _ hp.ne',w,u,v,c,b₀,min_le_left _ _,h,?_,so⟩
  intro r hr
  have o := duo_floor hr hp pl e y
  rw [f] at o
  exact (duo_premium hr hp pl v c).trans_le o

theorem joint_curve (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (t : Fintype.card V ≤ 2) (z : starMass d p R < 1) :
    ∃ a b q, JointCurve p R a b q := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := joint_shape hd hp pl e t z
  exact ⟨_,_,_,g⟩

end FormalResearch.Discrete.Paths.Fan
