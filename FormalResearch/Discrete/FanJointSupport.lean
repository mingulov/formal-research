import FormalResearch.Discrete.FanDuoCrossing

/-!
# The support dichotomy for a nontrivial binary row

Two distinct degrees with the smaller one positive force either a full
larger row or complementary neighborhoods, including zero prior atoms.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

theorem joint_two (t : Fintype.card V ≤ 2) (l : i ≠ j) : (univ : Finset V) = {i,j} := by
  apply (eq_of_subset_of_card_le (subset_univ _) ?_).symm
  simpa [card_insert_of_notMem,l] using t

theorem joint_cases (t : Fintype.card V ≤ 2) (l : i ≠ j) (v : V) : v = i ∨ v = j := by
  have h := mem_univ v
  rwa [joint_two t l,mem_insert,mem_singleton] at h

theorem joint_sum (t : Fintype.card V ≤ 2) (l : i ≠ j) (f : V → ℝ) :
    ∑ v, f v = f i+f j := by
  rw [joint_two t l,sum_pair l]

theorem joint_support (t : Fintype.card V ≤ 2) (n : 0 < rowMass p R i)
    (l : rowMass p R i < rowMass p R j) :
    (∀ y, hit R y j) ∨ (∀ y, hit R y j ↔ ¬ hit R y i) := by
  have g : ∃ v, hit R v i := by
    by_contra! h
    simp [rowMass,Law.mass,h,Law.av_const] at n
  obtain ⟨v,hv⟩ := g
  have a : ∃ w, hit R w j ∧ ¬ hit R w i := by
    by_contra! h
    apply l.not_ge
    rw [rowMass,rowMass,Law.mass,Law.mass]
    apply Law.av_le
    intro w
    by_cases b : hit R w j
    · simp [b,h w b]
    simp only [b,ite_false]
    split <;> norm_num
  obtain ⟨w,hw,u⟩ := a
  have f : v ≠ w := fun b => u (b ▸ hv)
  by_cases b : hit R v j
  · have z (y : V) : hit R y j := by
      rcases joint_cases t f y with rfl|rfl <;> assumption
    exact Or.inl z
  right
  intro y
  rcases joint_cases t f y with rfl|rfl
  · simp [hv,b]
  simp [hw,u]

def jointMap (R : (Fin 2 → V) → Prop) (i : V) : Fin 2 → V → Bool :=
  sides (fun x => decide (x=i)) (fun y => decide (hit R y i))

theorem joint_complement (t : Fintype.card V ≤ 2) (l : i ≠ j)
    (b : ∀ y, hit R y j ↔ ¬ hit R y i) :
    R = fun z => duoEquality (act (jointMap R i) z) := by
  funext z
  have h : R z = hit R (z 0) (z 1) := by
    unfold hit
    congr 1
    funext a
    fin_cases a <;> rfl
  rw [h]
  change hit R (z 0) (z 1) = (decide (hit R (z 0) i) = decide (z 1 = i))
  rcases joint_cases t l (z 1) with g|g
  · simp [g]
  simp [g,l.symm,b]

end FormalResearch.Discrete.Paths.Fan
