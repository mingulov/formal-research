import FormalResearch.Discrete.FanJointClosure

/-!
# A uniform positive obstruction to approximation on three tests

Each structural class misses a fixed rational target curve even in the
closure of its feasible region. The positive gap can depend on the three
degrees but not the priors, relation, or a lower bound on density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}
variable {m : ℕ}

theorem joint_reference (δ : Bool) :
    ∃ a b q, JointSignal a b q ∧ a+b*q^2 < 1 ∧ (a,b,q) ∉ jointClosed δ := by
  cases δ
  · refine ⟨2/3,2/3,2/3,by constructor <;> norm_num,by norm_num,fun w => ?_⟩
    have := w.2
    norm_num at this
  refine ⟨5/7,1,1/2,by constructor <;> norm_num,by norm_num,fun w => ?_⟩
  have := w.2
  norm_num at this

def jointError (d k m : ℕ) (a b q : ℝ) (z : JointPoint) :=
  max |a+b*q^d-jointReading z d|
    (max |a+b*q^k-jointReading z k| |a+b*q^m-jointReading z m|)

theorem joint_positive_gap (hd : 2 ≤ d) (hk : d < k) (hm : k < m)
    (δ : Bool) (g : JointSignal a b q) (l : a+b*q^2 < 1) (r : (a,b,q) ∉ jointClosed δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ jointClosed δ, ε < jointError d k m a b q z := by
  have h : Continuous (jointError d k m a b q) := by
    unfold jointError jointReading
    fun_prop
  obtain ⟨z,t,v⟩ := (joint_compact δ).exists_isMinOn
    ⟨_,joint_closed_flat _⟩ h.continuousOn
  have n : 0 < jointError d k m a b q z := by
    by_contra! e
    simp only [jointError,max_le_iff,abs_nonpos_iff,sub_eq_zero] at e
    have f : z = (a,b,q) := by
      apply joint_closed_decode hd hk hm g l t
      rintro j (rfl|rfl|rfl)
      · exact e.1
      · exact e.2.1
      exact e.2.2
    exact r (f ▸ t)
  obtain ⟨ε,n',f⟩ := exists_between n
  exact ⟨ε,n',fun _ u => f.trans_le (isMinOn_iff.mp v _ u)⟩

theorem joint_relative (p : 0 < x) (t : 0 < y) (l : x ≤ 1) (b : y ≤ 1)
    (n : 0 ≤ u) (f : x⁻¹ ≤ (1+u)*y⁻¹) (g : y⁻¹ ≤ (1+u)*x⁻¹) : |x-y| ≤ u := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ p t] at f
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ t p] at g
  exact abs_le.mpr ⟨by linarith only [f,mul_le_of_le_one_right n l],
    by linarith only [g,mul_le_of_le_one_right n b]⟩

def JointSeparated (d k m : ℕ) (ε : ℝ) (δ : Bool) :=
  ∃ (U : Type) (_ : Fintype U) (w : Fin 2 → Law U) (G : (Fin 2 → U) → Prop),
    Fintype.card U ≤ 2 ∧ 0 < Paths.density w G ∧ Paths.density w G < 1 ∧
    ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop},
      Fintype.card V ≤ 2 → decide (JointFull R) = δ →
      0 < Paths.density p R → Paths.density p R < 1 →
      ∃ j, (j = d ∨ j = k ∨ j = m) ∧
        ((1+ε)*pointPrice (starCopies 1 j) p R < pointPrice (starCopies 1 j) w G ∨
         (1+ε)*pointPrice (starCopies 1 j) w G < pointPrice (starCopies 1 j) p R)

end FormalResearch.Discrete.Paths.Fan
