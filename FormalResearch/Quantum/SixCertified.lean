import FormalResearch.Quantum.SixTests
import FormalResearch.Quantum.SixEngineReal
import FormalResearch.Quantum.SixBasis

/-!
# A universal crossing certificate at order six

The lower net supplies the free form. The other net certifies
its forced partner and has strictly positive coordinate residuals.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


theorem low_entry (l : Lens) (i j : ℕ) (g : i ≤ 5) (h : j ≤ 5) :
    0 ≤ baseline l (rod i).out (rod j).out - lowSide l (rod i).out (rod j).out := by
  by_cases a : i = 2 ∨ j = 2
  · have c : strong (change (rod i) (rod j)) lowScale := by
      rcases a with rfl|rfl
      · exact change_row_test j h
      · exact change_column_test i g
    have d := Ink.positive c l
    rw [change_real] at d
    exact (pos_of_mul_pos_right d (by positivity)).le
  · have f : ∀ k : ℕ, k ≤ 5 → k ≠ 2 → (rod k).out.c = 0 := by
      intro k b e
      interval_cases k <;> first | exact False.elim (e rfl) | norm_num [rod,Rod.out]
    rw [baseline,(lowSide_linear l).change l.fst,f i g (fun z => a (Or.inl z)),
      f j h (fun z => a (Or.inr z))]
    norm_num

theorem high_entry (l : Lens) (i j : ℕ) (g : i ≤ 5) (h : j ≤ 5) :
    0 < rotated l (rod i).out (rod j).out - highSide l (rod i).out (rod j).out := by
  have d := Ink.positive (loss_test i j g h) l
  rw [loss_real] at d
  exact pos_of_mul_pos_right d (by positivity)

theorem rotated_linear (l : Lens) : LinearPair (rotated l) :=
  (baseline_margins l).toLinearPair.partner _

theorem rotated_positive (l : Lens) {x y : Offset}
    (f : Tangent x l.t) (g : Tangent y l.k) (e : x ≠ origin) (h : y ≠ origin) :
    0 < rotated l x y := by
  have a := ((rotated_linear l).minus (highSide_linear l)).cone_strict
    (high_entry l) f.positive g.positive e h
  exact lt_of_le_of_lt (mesh_nonneg l f g highNet) (sub_pos.mp a)

theorem Lens.crosses (l : Lens) : Crosses (baseline l) l.t l.v l.k l.s := by
  refine ⟨baseline_margins l,?_,?_⟩
  · intro x y f g
    have a := ((rotated_linear l).minus (highSide_linear l)).cone
      (fun i j d e => (high_entry l i j d e).le) f.positive g.positive
    exact le_trans (mesh_nonneg l f g highNet) (sub_nonneg.mp a)
  · intro x y f g
    have a := ((baseline_margins l).toLinearPair.minus (lowSide_linear l)).cone
      (low_entry l) f.positive g.positive
    exact le_trans (mesh_nonneg l f g lowNet) (sub_nonneg.mp a)

theorem triangle_certificate : Triangle := by
  intro t v k s p q a b c
  exact ⟨_,(makeLens p q a b c).crosses⟩


end FormalResearch.Quantum.Renyi.Lower.Six
