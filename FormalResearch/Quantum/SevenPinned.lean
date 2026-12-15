import FormalResearch.Quantum.SevenMinimum

/-!
# Strictness on the pinned row and column

The signed payment is sharp only if a c-coordinate disappears or
the opposite offset vanishes. Keep both statements for the seam.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

variable {f : Offset → ℝ} {x y : Offset} {V : Offset → Offset → ℝ}

theorem AxisLine.pinned (h : AxisLine f) (a : ∀ i : ℕ, i ≤ 6 → 0 ≤ f (rod i).out)
    (b : x.Positive) (d : 0 < x.c) (e : 0 < f (rod 2).out) : 0 < f x := by
  rw [h.form]
  exact add_pos_of_nonneg_of_pos (mul_nonneg b.a (a _ (by decide)))
    (add_pos_of_nonneg_of_pos (mul_nonneg b.b (a _ (by decide)))
    (add_pos_of_pos_of_nonneg (mul_pos d e)
    (add_nonneg (mul_nonneg b.d (a _ (by decide)))
    (add_nonneg (mul_nonneg b.e (a _ (by decide))) (add_nonneg (mul_nonneg b.f (a _ (by decide)))
      (mul_nonneg b.g (a _ (by decide))))))))

theorem LinearPair.first_pin (a : LinearPair V)
    (b : ∀ i j : ℕ, i ≤ 6 → j ≤ 6 → 0 ≤ V (rod i).out (rod j).out)
    (c : ∀ j : ℕ, j ≤ 6 → 0 < V (rod 2).out (rod j).out)
    (f : x.Positive) (g : y.Positive) (e : 0 < x.c) (h : y ≠ origin) : 0 < V x y := by
  apply AxisLine.pinned (f:=fun p => V p y) (fun u v => a.left u v y) _ f e
  · exact AxisLine.strict (a.right _) c g h
  · intro i hi
    exact AxisLine.nonneg (a.right _) (fun j hj => b i j hi hj) g

theorem LinearPair.last_pin (a : LinearPair V)
    (b : ∀ i j : ℕ, i ≤ 6 → j ≤ 6 → 0 ≤ V (rod i).out (rod j).out)
    (c : ∀ i : ℕ, i ≤ 6 → 0 < V (rod i).out (rod 2).out)
    (f : x.Positive) (g : y.Positive) (e : x ≠ origin) (h : 0 < y.c) : 0 < V x y := by
  apply AxisLine.pinned (a.right x) _ g h
  · exact AxisLine.strict (f:=fun p => V p (rod 2).out) (fun u v => a.left u v _) c f e
  · intro j hj
    exact AxisLine.nonneg (f:=fun p => V p (rod j).out) (fun u v => a.left u v _)
      (fun i hi => b i j hi hj) f

theorem baseline_first (l : Lens) (a : Tangent x l.v) (b : Tangent y l.s)
    (e : 0 < x.c) (g : y ≠ origin) : pay x y < baseline l x y := by
  apply lt_of_le_of_lt (mesh_pay l a b lowCore)
  apply sub_pos.mp
  apply ((baseline_margins l).toLinearPair.minus (lowSide_linear l)).first_pin
    (low_entry l) _ a.positive b.positive e g
  intro j hj
  have d := Ink.positive (change_row_test j hj) l
  rw [change_real] at d
  exact pos_of_mul_pos_right d (by positivity)

theorem baseline_last (l : Lens) (a : Tangent x l.v) (b : Tangent y l.s)
    (e : x ≠ origin) (g : 0 < y.c) : pay x y < baseline l x y := by
  apply lt_of_le_of_lt (mesh_pay l a b lowCore)
  apply sub_pos.mp
  apply ((baseline_margins l).toLinearPair.minus (lowSide_linear l)).last_pin
    (low_entry l) _ a.positive b.positive e g
  intro i hi
  have d := Ink.positive (change_column_test i hi) l
  rw [change_real] at d
  exact pos_of_mul_pos_right d (by positivity)


end FormalResearch.Quantum.Renyi.Lower.Seven
