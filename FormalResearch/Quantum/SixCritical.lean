import FormalResearch.Quantum.SixCrossSharp

/-!
# All interior minimizers in price coordinates

Split off the seam once. Off the seam, only the direct type can minimize on the direct branch.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y v k : ℝ}

theorem Joint.ordered_type (u : Joint A B N E r) (s : Side A B (h x)) (t : Side N E (h y))
    (p : Pair x v) (q : Pair k y) (cut : 32 ≤ h x*h y) (i : y ≤ x)
    (g : 0 < y) (b : x < 1) (d : y < 1) (e : r = h (x*y)) :
    EitherType A B N E (h x) (h y) := by
  have f : k ≤ x := (h_compare q.x0 p.x0).mp
    (le_of_mul_le_mul_right (q.eq.le.trans cut) (h_pos q.y0))
  rcases le_or_gt k midpoint with h|h
  · have m : Pair midpoint midpoint := ⟨middle.pos.le,by linarith [middle.quarter],
      middle.pos.le,by linarith [middle.quarter],by rw [← sq,midpoint_square]⟩
    have l := q.antitone m h
    rcases u.half_tight s t (l.trans i) b l d e with ⟨a,_⟩|⟨a,c,j,_⟩
    · exact Or.inl a.1
    exact Or.inr (Or.inr ⟨by rw [a,c,← sq,sq_sqrt (by norm_num)],Or.inl j.1⟩)
  · exact u.cross_type s t p q f h g d b e

theorem pick_positive (e : 1 < p) (b : p ≤ 32) : 0 < pick p := by
  obtain ⟨i,_,f⟩ := pick_spec e.le b
  apply i.lt_of_ne
  intro j
  rw [← j] at f
  norm_num [h] at f
  linarith

theorem active (a : 0 < p) (b : q < 32) (c : 32 ≤ p*q) : 1 < p := by
  nlinarith only [c,mul_lt_mul_of_pos_left b a]

theorem Joint.types (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) (c : 32 ≤ p*q)
    (a : p < 32) (b : q < 32) (e : r = h (pick p*pick q)) : EitherType A B N E p q := by
  have f := (pick_spec s.range.1 s.range.2).2.2
  have g := (pick_spec t.range.1 t.range.2).2.2
  have l := pick_positive (active s.pos b c) a.le
  have j := pick_positive (active t.pos a (by rwa [mul_comm])) b.le
  have i := pick_strict s.range.1 a
  have k := pick_strict t.range.1 b
  have m := dual_parameters s.range.1 a.le
  have n := dual_parameters t.range.1 b.le
  rw [← f,← g]
  rcases le_total (pick q) (pick p) with d|d
  · exact u.ordered_type s.recover t.recover m n.flip (by rwa [f,g]) d j i k e
  · apply EitherType.swap
    exact (u.swap s t).ordered_type t.recover s.recover n m.flip (by rwa [f,g,mul_comm]) d l k i
      (by rwa [mul_comm])

theorem seam_pick (g : 0 < p) (h : 0 < q) (e : p*q = 32) :
    32/p = q ∧ 32/q = p :=
  ⟨(div_eq_iff g.ne').mpr (by rw [mul_comm,e]),(div_eq_iff h.ne').mpr e.symm⟩

theorem seam_joint (e : p*q = 32) (r : ℝ) : 32*r/(p*q) = r := by rw [e]; ring

theorem Joint.direct_types (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (c : 32 ≤ p*q) (a : p < 32) (b : q < 32) (e : r = h (pick p*pick q)) :
    Balanced A B (pick p) ∧ Balanced N E (pick q) ∨ p*q=32 ∧ Twin A B N E p q := by
  have i := pick_positive (active s.pos b c) a.le
  have j := pick_positive (active t.pos a (by rwa [mul_comm])) b.le
  have f := pick_strict s.range.1 a
  have g := pick_strict t.range.1 b
  have m := (pick_spec s.range.1 a.le).2.2
  have n := (pick_spec t.range.1 b.le).2.2
  rcases u.types s t c a b e with k|k|⟨d,k⟩
  · exact Or.inl (u.tight s t (Or.inl k) i f j g m n e)
  · exact Or.inl (u.tight s t (Or.inr k) i f j g m n e)
  · obtain ⟨l,r'⟩ := seam_pick s.pos t.pos d
    refine Or.inr ⟨d,?_⟩
    rw [Twin,l,r']
    exact (u.dual s t).tight s.dual t.dual k j g i f (n.trans l.symm) (m.trans r'.symm)
      (by rwa [seam_joint d,mul_comm])


end FormalResearch.Quantum.Renyi.Lower.Six
