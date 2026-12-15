import FormalResearch.Quantum.SixPin

/-!
# The only missing triangle at order six

This is a sufficient family of bilinear certificates. It is not
a claim of universal feasibility. It includes the noncentral
seam and excludes both degenerate endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Triangle : Prop :=
  ∀ (t v k s : ℝ), Pair t v → Pair k s → midpoint < k → k ≤ t → t < 1 →
    ∃ V, Crosses V t v k s

variable {p q r x y v k : ℝ}

theorem Joint.one (u : Joint A B N E r) (a : Side A B (h 1)) (b : Side N E (h y)) :
    r = h (1*y) := by
  have g : midpoint ≤ 1 := by linarith [middle.quarter]
  have c := a.sector (by norm_num)
  have f := c.center g le_rfl
  rw [show width 1 = 0 by norm_num [width],zero_mul] at f
  have j := energy_zero (l:=delta (portrait A B) 1) (by linarith [c.penalty_nn])
  have e := spread_inner (delta (portrait A B) 1) (delta (portrait N E) y) 1 y
  rw [delta_recover _ _ a.norm a.portrait_cost,delta_recover _ _ b.norm b.portrait_cost,
    u.portrait_inner a b,j] at e
  simp only [tax,score,width] at e
  linarith

theorem Triangle.larger (z : Triangle) (a : Side A B (h x)) (b : Side N E (h y))
    (u : Joint A B N E r) (p : Pair x v) (q : Pair k y)
    (cut : 32 ≤ h x*h y) (i : y ≤ x) : r ≤ h (x*y) := by
  rcases p.x1.eq_or_lt with e|e
  · subst x
    exact (u.one a b).le
  have f : k ≤ x := (h_compare q.x0 p.x0).mp
    (le_of_mul_le_mul_right (q.eq.le.trans cut) (h_pos q.y0))
  rcases le_or_gt k midpoint with d|d
  · have m : Pair midpoint midpoint := ⟨middle.pos.le,by linarith [middle.quarter],
      middle.pos.le,by linarith [middle.quarter],by rw [← sq,midpoint_square]⟩
    have l := q.antitone m d
    exact u.half a b (l.trans i) p.x1 l q.y1
  obtain ⟨_,w⟩ := z x v k y p q d f e
  exact u.crosses a b p q f w

theorem Triangle.direct (z : Triangle) (a : Side A B p) (b : Side N E q) (u : Joint A B N E r)
    (cut : 32 ≤ p*q) : r ≤ h (pick p*pick q) := by
  have i := dual_parameters a.range.1 a.range.2
  have j := dual_parameters b.range.1 b.range.2
  have g : 32 ≤ h (pick p)*h (pick q) := by
    rwa [(pick_spec a.range.1 a.range.2).2.2,(pick_spec b.range.1 b.range.2).2.2]
  rcases le_total (pick q) (pick p) with e|e
  · exact z.larger a.recover b.recover u i j.flip g e
  · rw [mul_comm]
    rw [mul_comm] at g
    exact z.larger b.recover a.recover (u.swap a b) j i.flip g e

theorem Triangle.reverse (e : Triangle) (s : Side A B p) (t : Side N E q) (u : Joint A B N E r)
    (cut : p*q ≤ 32) : r ≤ p*q*h (pick (32/p)*pick (32/q))/32 := by
  have a : 0 < p*q := mul_pos s.pos t.pos
  have i : 32 ≤ (32/p)*(32/q) := by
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
  exact ⟨a.range,b.range,(price_range z o m).1,e.direct a b c,e.reverse a b c⟩


theorem hgt_V5_six_of_triangle (e : Triangle) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S))
      (entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))) := by
  simp only [price_entropy]
  exact (e.bounds hp hq tp hr hs tr).entropy_form

end FormalResearch.Quantum.Renyi.Lower.Six
