import FormalResearch.Discrete.FanJointExact

/-!
# Which clipped exponential curves are possible?

A full high row and two complementary rows impose different restrictions
on the three parameters. In particular a coefficient below one forces the
first support, and some coefficient-one shapes force the second.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

def JointFull (R : (Fin 2 → V) → Prop) := ∃ i, ∀ y, hit R y i

structure JointSignal (a b q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1
  base : 0 < a
  base_lt : a < 1
  ratio : 1-a < q
  scale : 0 < b
  cap : b ≤ 1
  valid : b < 1 → 1 < a+b ∧ (1-a)*(a+b) = b*q

theorem joint_complement_scale (hp : 0 < P) (t : Fintype.card V ≤ 2) (l : i ≠ j)
    (e : Paths.density p R = P) (h : (p 1).p j < P) (u : 0 < rowMass p R i)
    (v : rowMass p R i < rowMass p R j) (g : ¬JointFull R) :
    tagWeight p P i = 1 := by
  have y := (joint_support t u v).resolve_left fun b => g ⟨j,b⟩
  have z : rowMass p R j = 1-rowMass p R i := by
    rw [rowMass,rowMass,← mass_compl]
    simp only [y]
  have r := joint_mean t l e
  have f : 0 < rowMass p R j := u.trans v
  apply min_eq_left
  rw [one_le_div hp]
  by_contra! n
  linarith only [mul_lt_mul_of_pos_right n u,mul_lt_mul_of_pos_right h f,r,
    congrArg (fun x : ℝ => P*x) z]

theorem joint_full_scale (hp : 0 < P) (pl : P < 1) (u : 0 < a) (n : 0 < q)
    (f : x+P*a = 1) (r : x*q = 1-a) (w : b = min 1 (x/P)) :
    (b < 1 → 1 < a+b ∧ (1-a)*(a+b) = b*q) ∧ (b = 1 → q ≤ 1-a^2) := by
  constructor
  · intro l
    have m : b = x/P := w.trans (min_eq_right
      ((min_lt_iff.mp (w.symm.trans_lt l)).resolve_left (lt_irrefl _)).le)
    have h : b*P = x := (eq_div_iff hp.ne').mp m
    have g : (a+b)*P = 1 := by linarith only [h,f]
    refine ⟨lt_of_mul_lt_mul_right (by rw [g,one_mul]; exact pl) hp.le,?_⟩
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc,g,mul_one,mul_right_comm b,h,r]
  intro y
  have i : P ≤ x := (one_le_div hp).mp
    (le_trans y.ge (w.trans_le (min_le_right _ _)))
  have z : 1 ≤ x*(1+a) := by linarith only [mul_le_mul_of_nonneg_right i u.le,f]
  linarith only [mul_le_mul_of_nonneg_right z n.le,congrArg (fun c : ℝ => c*(1+a)) r]

theorem joint_flags (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) (z : starMass d p R < 1) :
    ∃ a b q, JointSignal a b q ∧ JointCurve p R a b q ∧
      (¬JointFull R → b = 1) ∧ (JointFull R → b = 1 → q ≤ 1-a^2) := by
  obtain ⟨i,j,q,l,r,w,g,v⟩ := joint_shape hd hp pl e t z
  let a := tagWeight p P j
  let b := tagWeight p P i
  have h : a < 1 := by
    rw [v.exact _ hd] at z
    have y := (min_lt_iff.mp z).resolve_left (lt_irrefl _)
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg v.scale.le (pow_nonneg v.pos.le d))) y
  have k := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  have f : P*a = (p 1).p j := by
    change P*min _ _ = _
    rw [min_eq_right k.le,mul_div_cancel₀ _ hp.ne']
  have u : 0 < a := lt_min one_pos (div_pos g hp)
  have m := joint_weight t l p
  have s := joint_mean t l e
  have y := mul_pos hp v.pos
  have o := mul_lt_of_lt_one_right hp v.small
  have c : ¬JointFull R → b = 1 := joint_complement_scale hp t l e ((div_lt_one hp).mp k)
    (y.trans_eq r) ((r.symm.trans_lt o).trans_le w)
  have i₀ : 1-a < q := by
    have o₀ : rowMass p R j ≤ 1 := Law.mass_one _ _
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_sub,mul_one,f]
    linarith only [s,mul_le_of_le_one_right g.le o₀,
      congrArg (fun c : ℝ => c*rowMass p R i) m,
      mul_pos g (y.trans_eq r),r]
  have o₀ (b₀ : JointFull R) : (b < 1 → 1 < a+b ∧ (1-a)*(a+b) = b*q) ∧
      (b = 1 → q ≤ 1-a^2) := by
    obtain ⟨j',g'⟩ := b₀
    have c₀ : rowMass p R j' = 1 := by simp [rowMass,Law.mass,g',Law.av_const]
    rcases joint_cases t l j' with h|h
    · rw [h] at c₀; linarith only [o,r,c₀,pl]
    rw [h] at c₀
    apply joint_full_scale (x:=(p 1).p i) hp pl u v.pos (by rw [f]; exact m) _ rfl
    apply mul_left_cancel₀ hp.ne'
    rw [mul_sub,mul_one,f,mul_left_comm P,r]
    rw [c₀,mul_one] at s
    linarith only [s]
  refine ⟨a,b,q,⟨v.pos,v.small,u,h,i₀,v.scale,v.cap,?_⟩,v,c,fun b₀ => (o₀ b₀).2⟩
  intro o₁
  exact (o₀ (Classical.byContradiction fun m => o₁.ne (c m))).1 o₁

end FormalResearch.Discrete.Paths.Fan
