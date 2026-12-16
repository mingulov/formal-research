import FormalResearch.Discrete.PackedOddExcess

/-!
# A ternary quadratic form on more than nine points is isotropic

An elementary proof suffices for the one-coordinate obstruction.
If only zero vanished, both nonzero color classes would have size
at most four by the parallelogram identity.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]
  (Q : K → Trice)

def PlaneQuad (Q : K → Trice) :=
  ∀ x y, Q (x+y) + Q (x-y) = -(Q x + Q y)

theorem plane_signs : ∀ a b c : Trice, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a+b = -(c+c) → a = -c ∧ b = -c := by decide

omit [CharP K 3] [Fintype K] in
theorem plane_pair (h : PlaneQuad Q) (z : ∀ x, x ≠ 0 → Q x ≠ 0)
    {x y : K} {c : Trice} (p : c ≠ 0) (a : Q x = c) (b : Q y = c)
    (u : x ≠ y) (v : x ≠ -y) : Q (x+y) = -c ∧ Q (x-y) = -c := by
  have w := h x y
  rw [a,b] at w
  exact plane_signs _ _ _ (z _ (mt add_eq_zero_iff_eq_neg.mp v))
    (z _ (sub_ne_zero.mpr u)) p w

omit [Fintype K] in
theorem plane_double (x : K) : x+x = -x := by
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [← add_eq_zero_iff_eq_neg,show x+x+x = 3*x by ring,c,zero_mul]

theorem plane_four (h : PlaneQuad Q) (z : ∀ x, x ≠ 0 → Q x ≠ 0)
    {c : Trice} (p : c ≠ 0) : #{x | Q x = c} ≤ 4 := by
  by_contra! u
  let S := univ.filter (fun x => Q x = c)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card from lt_trans (by decide) u)
  obtain ⟨y,hy,g⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,-x} : Finset K).card < S.card from
      lt_of_le_of_lt ((card_insert_le _ _).trans (by simp)) u)
  have m : ({x,-x,y,-y} : Finset K).card ≤ 4 := by
    have t := card_insert_le y ({-y} : Finset K)
    have s := card_insert_le (-x) ({y,-y} : Finset K)
    have r := card_insert_le x ({-x,y,-y} : Finset K)
    rw [card_singleton] at t
    omega
  obtain ⟨w,hw,j⟩ := exists_mem_notMem_of_card_lt_card (m.trans_lt u)
  simp only [mem_insert,mem_singleton,not_or] at g j
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  have d := (mem_filter.mp hw).2
  have r := plane_pair Q h z p b a g.1 g.2
  have s := plane_pair Q h z p d a j.1 j.2.1
  have t := plane_pair Q h z p d b j.2.2.1 j.2.2.2
  have f : -c ≠ c := (show ∀ e : Trice, e ≠ 0 → -e ≠ e by decide) c p
  have k : w+x ≠ -(y+x) := by
    intro l
    have e := add_eq_zero_iff_eq_neg.mpr l
    rw [show w+x+(y+x) = (w+y)+(x+x) by ring,plane_double,← sub_eq_add_neg] at e
    exact f (t.1.symm.trans ((congrArg Q (sub_eq_zero.mp e)).trans a))
  have v := (plane_pair Q h z (neg_ne_zero.mpr p) s.1 r.1
    (fun l => j.2.2.1 (add_right_cancel l)) k).2
  rw [add_sub_add_right_eq_sub,neg_neg] at v
  exact f (t.2.symm.trans v)

theorem plane_isotropic (h : PlaneQuad Q) (u : 9 < Fintype.card K) :
    ∃ x : K, x ≠ 0 ∧ Q x = 0 := by
  by_contra! z
  let A := univ.filter (fun x => Q x = 1)
  let B := univ.filter (fun x => Q x = -1)
  have p : A.card ≤ 4 := plane_four Q h z one_ne_zero
  have q : B.card ≤ 4 := plane_four Q h z (neg_ne_zero.mpr one_ne_zero)
  have f : univ ⊆ insert 0 (A ∪ B) := by
    intro x _
    by_cases e : x = 0
    · exact mem_insert.mpr (Or.inl e)
    have t := (show ∀ c : Trice, c ≠ 0 → c = 1 ∨ c = -1 by decide) (Q x) (z x e)
    rw [mem_insert,mem_union]
    exact Or.inr (by simpa only [A,B,mem_filter,mem_univ,true_and] using t)
  have j := (card_le_card f).trans (card_insert_le _ _)
  rw [card_univ] at j
  have m := card_union_le A B
  omega

end FormalResearch.Discrete.Tight.Packed
