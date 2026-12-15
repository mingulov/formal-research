import FormalResearch.Quantum.SevenWindow
import FormalResearch.Quantum.SevenPrice
import FormalResearch.Quantum.SevenEndpoint

/-!
# A single real triangle suffices at order seven

This reduction keeps the full ambient state space, complex phases
and both branches of the conjecture. Triangle is a scalar premise.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Triangle : Prop :=
  ∀ (t v k s : ℝ), Pair t v → Pair k s → 3/13 ≤ t → k ≤ t → t < 1 →
    ∀ l r : Spectrum, l.Window t v → r.Window s k → l.inner r ≤ h (t*s)

variable {p q r x y v k : ℝ}

theorem Triangle.larger (z : Triangle) (a : Side A B (h x)) (b : Side N E (h y))
    (u : Joint A B N E r) (p : Pair x v) (q : Pair k y)
    (cut : 64 ≤ h x*h y) (i : y ≤ x) : r ≤ h (x*y) := by
  rcases p.x1.eq_or_lt with e|e
  · subst x
    exact (u.one a b).le
  have f : k ≤ x := (h_compare q.x0 p.x0).mp
    (le_of_mul_le_mul_right (q.eq.le.trans cut) (h_pos q.y0))
  have g : 3/13 ≤ x := by
    have d := (h_compare q.y0 p.x0).mpr i
    have c : 8 ≤ h x := by
      by_contra! h
      linarith [mul_lt_mul_of_pos_left h (h_pos q.y0)]
    exact (h_compare (by norm_num) p.x0).mp ((by norm_num [h] : h (3/13) ≤ 8).trans c)
  rw [← u.portrait_inner a b]
  exact z x v k y p q g f e _ _ (a.window p) (b.window q.flip)

theorem Triangle.direct (z : Triangle) (a : Side A B p) (b : Side N E q) (u : Joint A B N E r)
    (cut : 64 ≤ p*q) : r ≤ h (pick p*pick q) := by
  have i := dual_parameters a.range.1 a.range.2
  have j := dual_parameters b.range.1 b.range.2
  have g : 64 ≤ h (pick p)*h (pick q) := by
    rwa [(pick_spec a.range.1 a.range.2).2.2,(pick_spec b.range.1 b.range.2).2.2]
  rcases le_total (pick q) (pick p) with e|e
  · exact z.larger a.recover b.recover u i j.flip g e
  · rw [mul_comm]
    rw [mul_comm] at g
    exact z.larger b.recover a.recover (u.swap a b) j i.flip g e

theorem Triangle.reverse (e : Triangle) (s : Side A B p) (t : Side N E q) (u : Joint A B N E r)
    (cut : p*q ≤ 64) : r ≤ p*q*h (pick (64/p)*pick (64/q))/64 := by
  have a : 0 < p*q := mul_pos s.pos t.pos
  have i : 64 ≤ (64/p)*(64/q) := by
    rw [div_mul_div_comm,le_div_iff₀ a]
    linarith
  have f := e.direct s.dual t.dual (u.dual s t) i
  rw [div_le_iff₀ a] at f
  linarith

theorem Triangle.bounds (e : Triangle) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Bounds (price P Q) (price R S) (price (xorZero P Q R S) (xorOne P Q R S)) := by
  have a := side hp hq tp
  have b := side hr hs tr
  have c := joint hp hq tp hr hs tr
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have m : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  exact ⟨a.range,b.range,(side z o m).low,e.direct a b c,e.reverse a b c⟩


theorem hgt_V5_seven_of_triangle (e : Triangle) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Statement (entropy 7 (cq P Q)) (entropy 7 (cq R S))
      (entropy 7 (cq (xorZero P Q R S) (xorOne P Q R S))) := by
  simp only [price_entropy]
  exact (e.bounds hp hq tp hr hs tr).entropy_form

end FormalResearch.Quantum.Renyi.Lower.Seven
