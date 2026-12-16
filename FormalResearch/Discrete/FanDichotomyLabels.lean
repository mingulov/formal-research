import FormalResearch.Discrete.FanDichotomySelect

/-!
# The two-column geometry and its disjoint case
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {D' : V → ℝ} {q : Law V}

theorem dichotomy_order {u v : V} (a : u ≠ v) (w : (univ : Finset V) = {u,v})
    (l : D' u ≤ D' v) (e : q.av D' = P) :
    (∃ x, P ≤ D' x ∧ 1/4 ≤ q.p x) ∨
    ∃ x y, q.p y < 1/4 ∧ q.p x = 1-q.p y ∧ D' x < P ∧ P ≤ D' y ∧
      (1-q.p y)*D' x+q.p y*D' y = P := by
  have g := q.total
  rw [w,sum_pair a] at g
  rw [Law.av,w,sum_pair a] at e
  have z : q.p u = 1-q.p v := by linarith only [g]
  have f : P ≤ D' v := by
    linarith only [e,mul_le_mul_of_nonneg_left l (q.nn u),congrArg (fun y => y*D' v) g]
  by_cases b : 1/4 ≤ q.p v
  · exact Or.inl ⟨v,f,b⟩
  by_cases n : P ≤ D' u
  · exact Or.inl ⟨u,n,by linarith only [b,g]⟩
  exact Or.inr ⟨u,v,lt_of_not_ge b,z,lt_of_not_ge n,f,by rw [← z]; exact e⟩

theorem dichotomy_labels (size : Fintype.card V ≤ 2) (e : q.av D' = P) :
    (∃ x, P ≤ D' x ∧ 1/4 ≤ q.p x) ∨
    ∃ x y, q.p y < 1/4 ∧ q.p x = 1-q.p y ∧ D' x < P ∧ P ≤ D' y ∧
      (1-q.p y)*D' x+q.p y*D' y = P := by
  rcases le_or_gt (Fintype.card V) 1 with l|l
  · obtain ⟨x,_⟩ := q.exists_pos
    have f := Fintype.card_le_one_iff.mp l
    have y : (univ : Finset V) = {x} := by ext z; simp [f z x]
    have g := q.total
    rw [y,sum_singleton] at g
    rw [Law.av,y,sum_singleton,g,one_mul] at e
    exact Or.inl ⟨x,e.ge,by linarith only [g]⟩
  obtain ⟨u,v,a,w⟩ := Finset.card_eq_two.mp
    (show (univ : Finset V).card = 2 by rw [card_univ]; omega)
  rcases le_total (D' u) (D' v) with h|h
  · exact dichotomy_order a w h e
  exact dichotomy_order a.symm (by rw [w,pair_comm]) h e

theorem dichotomy_disjoint (size : Fintype.card V ≤ 2) {x y : V}
    (l : brushCol R q x < brushCol R q y) (u : brushCol R q y < 1) :
    brushCol R q x+brushCol R q y ≤ 1 := by
  obtain ⟨v,hv,nv⟩ : ∃ v, R (sides v y) ∧ ¬ R (sides v x) := by
    by_contra! f
    apply l.not_ge
    apply Law.av_le
    intro v
    by_cases h : R (sides v y)
    · simp [brushMark,h,f v h]
    simp [brushMark,h]; split <;> norm_num
  have d (w : V) (h : R (sides w x)) : ¬ R (sides w y) := by
    intro e
    have a : w ≠ v := by intro g; exact nv (g ▸ h)
    have b : (univ : Finset V) = {w,v} :=
      (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,card_pair a]; exact size)).symm
    apply u.not_ge
    conv_lhs => rw [← q.av_const 1]
    apply Law.av_le
    intro i
    have g := mem_univ i
    rw [b,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl <;> simp [brushMark,e,hv]
  rw [brushCol,brushCol,← Law.av_add]
  apply Law.av_bound
  intro w
  by_cases h : R (sides w x)
  · simp [brushMark,h,d w h]
  simp [brushMark,h]; split <;> norm_num

end FormalResearch.Discrete.Paths.Fan
