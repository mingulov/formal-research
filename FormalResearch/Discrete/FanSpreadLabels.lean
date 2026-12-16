import FormalResearch.Discrete.FanSpreadSmall

/-!
# Binary labels ordered by degree and the nested support alternative
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law V} {f : V → ℝ}

theorem spread_pair {x y : V} (o : (univ : Finset V) = {x,y}) (d : x ≠ y)
    (l : f x ≤ f y) (e : q.av f = P) :
    ∃ u v, (∀ z, z = u ∨ z = v) ∧ q.p u = 1-q.p v ∧ f u ≤ P ∧ P ≤ f v ∧
      (1-q.p v)*f u+q.p v*f v = P := by
  have n := q.total
  rw [o,sum_pair d] at n
  rw [Law.av,o,sum_pair d] at e
  have g : q.p x = 1-q.p y := by linarith only [n]
  refine ⟨x,y,?_,g,?_,?_,by rw [← g]; exact e⟩
  · intro z
    simpa only [mem_insert,mem_singleton] using (show z ∈ ({x,y} : Finset V) by rw [← o]; exact mem_univ z)
  · linarith only [e,mul_le_mul_of_nonneg_left l (q.nn y),congrArg (fun t => t*f x) n]
  linarith only [e,mul_le_mul_of_nonneg_left l (q.nn x),congrArg (fun t => t*f y) n]

theorem spread_labels (size : Fintype.card V ≤ 2) (e : q.av f = P) :
    (∃ v, P ≤ f v ∧ q.p v = 1) ∨
    ∃ x y, (∀ z, z = x ∨ z = y) ∧ q.p x = 1-q.p y ∧ f x ≤ P ∧ P ≤ f y ∧
      (1-q.p y)*f x+q.p y*f y = P := by
  rcases le_or_gt (Fintype.card V) 1 with l|l
  · obtain ⟨v,_⟩ := q.exists_pos
    have g := Fintype.card_le_one_iff.mp l
    have w : (univ : Finset V) = {v} := by ext z; simp [g z v]
    have n := q.total
    rw [w,sum_singleton] at n
    rw [Law.av,w,sum_singleton,n,one_mul] at e
    exact Or.inl ⟨v,e.ge,n⟩
  obtain ⟨u,v,d,w⟩ := Finset.card_eq_two.mp
    (show (univ : Finset V).card = 2 by rw [card_univ]; omega)
  right
  rcases le_total (f u) (f v) with t|t
  · exact spread_pair w d t e
  exact spread_pair (by rw [w,pair_comm]) d.symm t e

theorem spread_nested (size : Fintype.card V ≤ 2) {x y : V}
    (l : brushCol R q x < 1) (h : 1 < brushCol R q x+brushCol R q y) :
    ∀ s, R (sides s x) → R (sides s y) := by
  let X := fun s => R (sides s x)
  let Y := fun s => R (sides s y)
  have a : 0 < q.mass (fun s => X s ∧ Y s) :=
    (sub_pos.mpr h).trans_le (spread_overlap q X Y)
  obtain ⟨u,⟨v,w⟩,_⟩ := spread_max size a
  intro s f
  by_contra g
  have d : s ≠ u := fun t => g (t.symm ▸ w)
  have b : (univ : Finset V) = {s,u} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,card_pair d]; exact size)).symm
  have z : ∀ k, X k := by
    intro k
    have e := mem_univ k
    rw [b,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact f
    exact v
  apply l.ne
  change q.mass X = 1
  simp [Law.mass,z,Law.av_const]

end FormalResearch.Discrete.Paths.Fan
