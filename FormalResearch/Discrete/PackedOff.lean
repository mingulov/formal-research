import FormalResearch.Discrete.PackedScalar

/-!
# Off-diagonal equations isolate each pair

Changing leaf j in row i removes every summand except the unique
wedge {i,j}, even though all wedges use the same hub.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


def contains (g : Pair s) (i : Fin s) := i = lo g ∨ i = hi g

theorem pair_unique (g h : Pair s) (a : contains h (lo g)) (b : contains h (hi g)) : g = h := by
  have n : lo g < hi g := g.property
  have m : lo h < hi h := h.property
  unfold contains at a b
  exact Subtype.ext (Prod.ext (show lo g = lo h by omega) (show hi g = hi h by omega))

variable [NeZero l] (f : LayoutOf k s) (loc : Role k ≃ Fin r)
  (u : Fin l → Role k → J)

theorem wedge_off (i j : Fin s) (g : Pair s) (h : ¬(contains g i ∧ contains g j))
    (B : TripleTable J) (M : PairTable J) :
    delta loc u (atLeaf f j) (wedge f i g B M) = 0 := by
  by_cases a : contains g i
  · have b := not_or.mp (show ¬contains g j from fun t => h ⟨a,t⟩)
    have z := seen_other loc u (leaf_ne f b.1)
    have y := seen_other loc u (leaf_ne f b.2)
    have w := seen_other loc u (center_ne f j)
    unfold wedge
    split
    · simp only [delta,shared,pulse,Pi.sub_apply,z,y,w,sub_self]
    split <;> simp only [delta,shared,pulse,Pi.zero_apply,Pi.add_apply,z,y,w,sub_self]
  have b := not_or.mp a
  simp [wedge,b.1,b.2,delta]

theorem off_diagonal (B : Lights s J) (M : Covers s J) (N : Spokes s J)
    (g : Pair s) (i j : Fin s) (a : i ≠ j)
    (one : ∀ h : Pair s, contains h i → contains h j → g = h) :
    delta loc u (atLeaf f j) (row f B M N i) =
      delta loc u (atLeaf f j) (wedge f i g (B g) (M g)) := by
  have z : delta loc u (atLeaf f j) (spoke f i (N i)) = 0 :=
    pair_other loc u (leaf_ne f a.symm) (center_ne f j) _
  rw [row,delta_add,z,zero_add,loadRow,delta_sum,sum_eq_single g]
  · intro h _ ne
    exact wedge_off f loc u i j h (fun t => ne (one h t.1 t.2).symm) _ _
  exact fun e => (e (mem_univ _)).elim

def differences (M : Covers s J) (g : Pair s) :=
  pairDiff loc u (atLeaf f (lo g)) (atLeaf f (hi g)) (M g)

def variation (B : Lights s J) (g : Pair s) (i : Fin s) :=
  delta loc u (atLeaf f i) (pulse f g (B g))

def Silent (B : Lights s J) (M : Covers s J) (N : Spokes s J) :=
  ∀ i j, delta loc u (atLeaf f j) (row f B M N i) = 0

theorem force_pair {B : Lights s J} {M : Covers s J} {N : Spokes s J}
    (h : Silent f loc u B M N) (g : Pair s) :
    differences f loc u M g = -variation f loc u B g (lo g) ∧
    variation f loc u B g (lo g) = variation f loc u B g (hi g) := by
  have ne : lo g ≠ hi g := g.property.ne
  have x := h (lo g) (hi g)
  have y := h (hi g) (lo g)
  rw [off_diagonal f loc u B M N g _ _ ne (pair_unique g),wedge,if_pos rfl,delta_sub] at x
  rw [off_diagonal f loc u B M N g _ _ ne.symm (fun b t a => pair_unique g b a t),
    wedge,if_neg ne.symm,if_pos rfl,delta_add] at y
  have neg : delta loc u (atLeaf f (hi g)) (shared f g (M g)) =
      -differences f loc u M g := pair_opposite loc u (leaf_ne f ne) _
  rw [neg] at x
  have eq : differences f loc u M g = -variation f loc u B g (lo g) :=
    eq_neg_of_add_eq_zero_left y
  rw [eq,neg_neg] at x
  exact ⟨eq,sub_eq_zero.mp x⟩

end FormalResearch.Discrete.Tight.Packed
