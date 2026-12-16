import FormalResearch.Discrete.FanJointBinary

/-!
# Classification of all binary price sequences

Over an unrestricted set of independent binary priors there are just two
necessary supports. Every nonconstant trace determines all three parameters
from any three degrees beyond the initial run of unit costs.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

def JointTrace (f : ℕ → ℝ) :=
  ∃ (V : Type) (_ : Fintype V) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
    Fintype.card V ≤ 2 ∧ 0 < Paths.density p R ∧ Paths.density p R < 1 ∧
    ∀ j, 2 ≤ j → starMass j p R = f j

def JointFit (R : (Fin 2 → V) → Prop) (f : ℕ → ℝ) :=
  ∃ p : Fin 2 → Law V, 0 < Paths.density p R ∧ Paths.density p R < 1 ∧
    ∀ j, 2 ≤ j → starMass j p R = f j

def JointForm (f : ℕ → ℝ) :=
  (∀ j, 2 ≤ j → f j = 1) ∨ ∃ a b q, JointSignal a b q ∧
    ∀ j, 2 ≤ j → f j = min 1 (a+b*q^j)

theorem joint_flat_coins : JointFit duoEquality (fun _ => 1) := by
  let c := coin (1/2) (by norm_num) (by norm_num)
  let p (_ : Fin 2) := c
  have a (i : Bool) : c.p i = 1/2 := by cases i <;> norm_num [c,coin]
  have e : Paths.density p duoEquality = 1/2 := by
    rw [← row_mean]
    change (p 1).av (rowMass p duoEquality) = _
    rw [duo_rows,Law.av,Fintype.sum_bool]
    norm_num [p,a]
  have hp : (0:ℝ) < 1/2 := by norm_num
  have pl : (1:ℝ)/2 < 1 := by norm_num
  refine ⟨p,hp.trans_eq e.symm,e.trans_lt pl,?_⟩
  intro j hj
  have y (i : Bool) (_ : i ≠ true) : (1:ℝ)/2 ≤ rowMass p duoEquality i := by
    rw [duo_rows]; exact (a i).ge
  have z := duo_floor hj hp pl e y
  have t : tagRatio p duoEquality (1/2) true = 1 := by
    rw [tagRatio,duo_rows,a true,div_self hp.ne',min_self]
  rw [t,orValue_end _ hp pl] at z
  exact le_antisymm (star_copy_value hj hp pl e).2.1 z

theorem joint_trace_form (f : ℕ → ℝ) (u : JointTrace f) : JointForm f := by
  obtain ⟨V,_,p,R,c,n,l,g⟩ := u
  by_cases z : ∀ j, 2 ≤ j → f j = 1
  · exact Or.inl z
  push Not at z
  obtain ⟨d,h,b⟩ := z
  have w := (star_copy_value h n l rfl).2.1.lt_of_ne (by rw [g _ h]; exact b)
  obtain ⟨a,b,q,r,v,_⟩ := joint_flags h n l rfl c w
  exact Or.inr ⟨a,b,q,r,fun j hj => (g _ hj).symm.trans (v.exact _ hj)⟩

theorem joint_form_fit (f : ℕ → ℝ) (u : JointForm f) :
    JointFit duoEquality f ∨ JointFit binary f := by
  rcases u with h|⟨a,b,q,s,v⟩
  · obtain ⟨p,n,l,t⟩ := joint_flat_coins
    exact Or.inl ⟨p,n,l,fun j hj => (t _ hj).trans (h _ hj).symm⟩
  rcases s.cap.eq_or_lt with g|g
  · obtain ⟨p,P,n,l,e,w⟩ := duo_coins (sub_pos.mpr s.base_lt) s.ratio s.small
    refine Or.inl ⟨p,n.trans_eq e.symm,e.trans_lt l,?_⟩
    intro j hj
    rw [w _ hj,sub_sub_cancel,v _ hj,g,one_mul]
  obtain ⟨p,n,l,w⟩ := joint_or_curve s (fun a => False.elim (g.ne a))
  exact Or.inr ⟨p,n,l,fun j hj => (w _ hj).trans (v _ hj).symm⟩

theorem joint_trace_iff (f : ℕ → ℝ) : JointTrace f ↔ JointForm f := by
  refine ⟨joint_trace_form f,fun z => ?_⟩
  rcases joint_form_fit f z with ⟨a,n,l,g⟩|⟨a,n,l,g⟩
  · exact ⟨Bool,inferInstance,a,duoEquality,by simp,n,l,g⟩
  exact ⟨Bool,inferInstance,a,binary,by simp,n,l,g⟩

theorem joint_supports_iff (f : ℕ → ℝ) :
    JointTrace f ↔ JointFit duoEquality f ∨ JointFit binary f := by
  refine ⟨fun z => joint_form_fit f (joint_trace_form f z),?_⟩
  rintro (⟨a,n,l,g⟩|⟨a,n,l,g⟩)
  · exact ⟨Bool,inferInstance,a,duoEquality,by simp,n,l,g⟩
  exact ⟨Bool,inferInstance,a,binary,by simp,n,l,g⟩

end FormalResearch.Discrete.Paths.Fan
