import FormalResearch.Discrete.FanJointTernary

/-!
# Fixed-support constraints survive passage to the boundary

Use closed supersets of the actual parameter regions. Unlike the space
of inputs with 0 < density < 1 these sets are compact; this also handles
degeneration of priors or density along a sequence.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}
variable {m : ℕ}

abbrev JointPoint := ℝ × ℝ × ℝ

def jointReading (z : JointPoint) (j : ℕ) := min 1 (z.1+z.2.1*z.2.2^j)

def jointClosed (δ : Bool) : Set JointPoint :=
  Set.Icc (0 : JointPoint) 1 ∩
    (if δ then {z | z.2.2 ≤ 1-z.1^2} ∪ {z | (1-z.1)*(z.1+z.2.1) = z.2.1*z.2.2}
      else {z | z.2.1 = 1})

theorem joint_compact (δ : Bool) : IsCompact (jointClosed δ) := by
  refine isCompact_Icc.inter_right ?_
  cases δ
  · exact isClosed_eq (by fun_prop) continuous_const
  exact (isClosed_le (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))

theorem joint_closed_flat (δ : Bool) : (1,1,0) ∈ jointClosed δ := by
  refine ⟨⟨⟨zero_le_one,zero_le_one,le_rfl⟩,le_rfl,le_rfl,zero_le_one⟩,?_⟩
  cases δ <;> norm_num

theorem joint_closed_fit (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) :
    ∃ z ∈ jointClosed (decide (JointFull R)), ∀ j, 2 ≤ j → starMass j p R = jointReading z j := by
  by_cases f : ∀ j, 2 ≤ j → starMass j p R = 1
  · exact ⟨_,joint_closed_flat _,fun j hj => by rw [f _ hj]; simp [jointReading,
      zero_pow (by omega : j ≠ 0)]⟩
  push Not at f
  obtain ⟨d,h,c⟩ := f
  obtain ⟨a,b,q,r,v,w,g⟩ := joint_flags h hp pl e t
    ((star_copy_value h hp pl e).2.1.lt_of_ne c)
  refine ⟨(a,b,q),⟨⟨⟨r.base.le,r.scale.le,r.pos.le⟩,r.base_lt.le,r.cap,r.small.le⟩,?_⟩,v.exact⟩
  by_cases z : JointFull R
  · simp only [decide_eq_true z,ite_true,Set.mem_union,Set.mem_ofPred_eq]
    rcases r.cap.eq_or_lt with l|l
    · exact Or.inl (g z l)
    exact Or.inr (r.valid l).2
  simp [z,w z]

theorem joint_closed_decode {δ : Bool} {z : JointPoint}
    (hd : 2 ≤ d) (hk : d < k) (hm : k < m) (g : JointSignal a b q)
    (l : a+b*q^2 < 1) (t : z ∈ jointClosed δ)
    (f : ∀ j, j = d ∨ j = k ∨ j = m → a+b*q^j = jointReading z j) :
    z = (a,b,q) := by
  have v (j : ℕ) (u : j = d ∨ j = k ∨ j = m) : a+b*q^j = z.1+z.2.1*z.2.2^j := by
    have r := (add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one g.pos.le g.small.le (by omega : 2 ≤ j)) g.scale.le) a).trans_lt l
    exact (f j u).trans (min_eq_right
      ((min_lt_iff.mp ((f j u).symm.trans_lt r)).resolve_left (lt_irrefl _)).le)
  have w : 0 < z.2.1*(z.2.2^d-z.2.2^k) := by
    linarith only [v _ (Or.inl rfl),v _ (Or.inr (Or.inl rfl)),
      mul_pos g.scale (sub_pos.mpr (duo_powers hk g.pos g.small))]
  have y : 0 ≤ z.2.1 := t.1.1.2.1
  have n : 0 ≤ z.2.2 := t.1.1.2.2
  have o : z.2.2 ≤ 1 := t.1.2.2.2
  have p := pos_of_mul_pos_right w y
  have c := pos_of_mul_pos_left w p.le
  have i : 0 < z.2.2 := by
    refine lt_of_le_of_ne n ?_
    intro r
    rw [← r,zero_pow (by omega : d ≠ 0),zero_pow (by omega : k ≠ 0),sub_self] at p
    exact lt_irrefl _ p
  have j : z.2.2 < 1 := by
    refine lt_of_le_of_ne o ?_
    intro r
    rw [r,one_pow,one_pow,sub_self] at p
    exact lt_irrefl _ p
  obtain ⟨u₁,u₂,u₃⟩ := joint_identify hk hm g c i j v
  rw [u₁,u₂,u₃]

end FormalResearch.Discrete.Paths.Fan
