import FormalResearch.Quantum.SevenTests
import FormalResearch.Quantum.SevenEngineReal
import FormalResearch.Quantum.SevenBasis

/-!
# A universal crossing certificate at order seven

The lower net supplies the free form. The other net certifies
its forced partner and has strictly positive coordinate residuals.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


theorem low_entry (l : Lens) (i j : ℕ) (g : i ≤ 6) (h : j ≤ 6) :
    0 ≤ baseline l (rod i).out (rod j).out - lowSide l (rod i).out (rod j).out := by
  by_cases a : i = 2 ∨ j = 2
  · have c : strong (change (rod i) (rod j)) lowScale true := by
      rcases a with rfl|rfl
      · exact change_row_test j h
      · exact change_column_test i g
    have d := Ink.positive c l
    rw [change_real] at d
    exact (pos_of_mul_pos_right d (by positivity)).le
  · have f : ∀ k : ℕ, k ≤ 6 → k ≠ 2 → (rod k).out.c = 0 := by
      intro k b e
      interval_cases k <;> first | exact False.elim (e rfl) | norm_num [rod,Rod.out]
    rw [baseline,(lowSide_linear l).change l.fst,f i g (fun z => a (Or.inl z)),
      f j h (fun z => a (Or.inr z))]
    norm_num

theorem high_entry (l : Lens) (i j : ℕ) (g : i ≤ 6) (h : j ≤ 6) :
    0 < rotated l (rod i).out (rod j).out - highSide l (rod i).out (rod j).out := by
  have d := Ink.positive (loss_test i j g h) l
  rw [loss_real] at d
  exact pos_of_mul_pos_right d (by positivity)

theorem rotated_linear (l : Lens) : LinearPair (rotated l) :=
  (baseline_margins l).toLinearPair.partner _

theorem rotated_positive (l : Lens) {x y : Offset}
    (f : Tangent x l.t) (g : Tangent y l.k) (e : x ≠ origin) (h : y ≠ origin) :
    pay x y < rotated l x y := by
  have a := ((rotated_linear l).minus (highSide_linear l)).cone_strict
    (high_entry l) f.positive g.positive e h
  exact lt_of_le_of_lt (mesh_pay l f g highCore) (sub_pos.mp a)

theorem Lens.crosses (l : Lens) : Crosses (baseline l) l.t l.v l.k l.s := by
  refine ⟨baseline_margins l,?_,?_⟩
  · intro x y f g
    have a := ((rotated_linear l).minus (highSide_linear l)).cone
      (fun i j d e => (high_entry l i j d e).le) f.positive g.positive
    exact le_trans (mesh_pay l f g highCore) (sub_nonneg.mp a)
  · intro x y f g
    have a := ((baseline_margins l).toLinearPair.minus (lowSide_linear l)).cone
      (low_entry l) f.positive g.positive
    exact le_trans (mesh_pay l f g lowCore) (sub_nonneg.mp a)

theorem triangle_certificate : Triangle := by
  apply triangle_of_crosses
  intro t v k s p q a b c
  exact ⟨_,(makeLens p q a b c).crosses⟩


end FormalResearch.Quantum.Renyi.Lower.Seven
