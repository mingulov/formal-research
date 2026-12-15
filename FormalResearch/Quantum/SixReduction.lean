import FormalResearch.Quantum.SixCuts

/-!
# A one-branch, fixed-size sufficient test for the unrestricted question

These are reductions, not assertions that either real inequality
holds everywhere. A failure of the relaxation alone would not
constitute a counterexample to the quantum conjecture.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


/-- x,y and z,t are complementary squared biases. -/
def PolyTest : Prop :=
  ∀ (x y z t : ℝ) (l r : Spectrum), Pair x y → Pair z t → 32 ≤ h x*h z →
    l.Poly x y → r.Poly z t → l.inner r ≤ h (x*z)

/-- Retain all coefficient choices in the two 3 by 3 tests. -/
def GramTest : Prop :=
  ∀ (x z : ℝ) (l r : Spectrum), 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 → 32 ≤ h x*h z →
    l.Window (h x) → r.Window (h z) → l.inner r ≤ h (x*z)

theorem PolyTest.toGram (e : PolyTest) : GramTest := by
  intro x z l r a b c d cut i j
  have f := dual_parameters (h_low a) (h_high a b)
  have g := dual_parameters (h_low c) (h_high c d)
  rw [pick_h a b] at f
  rw [pick_h c d] at g
  exact e _ _ _ _ l r f g cut (i.poly rfl _) (j.poly rfl _)

variable {p q r : ℝ}

theorem Side.range (s : Side A B p) : 1 ≤ p ∧ p ≤ 32 := by
  rw [s.price]
  exact ⟨by linarith [s.cone.nonneg s.a s.b],price_bound s.a s.b s.norm s.cone⟩

theorem GramTest.direct (e : GramTest) (s : Side A B p) (t : Side N E q) (u : Joint A B N E r)
    (cut : 32 ≤ p*q) : r ≤ h (pick p*pick q) := by
  obtain ⟨a,b,f⟩ := pick_spec s.range.1 s.range.2
  obtain ⟨c,d,g⟩ := pick_spec t.range.1 t.range.2
  rw [← u.portrait_inner s t]
  exact e _ _ _ _ a b c d (by rwa [f,g]) (by rw [f]; exact s.window) (by rw [g]; exact t.window)

theorem GramTest.reverse (e : GramTest) (s : Side A B p) (t : Side N E q) (u : Joint A B N E r)
    (cut : p*q ≤ 32) : r ≤ p*q*h (pick (32/p)*pick (32/q))/32 := by
  have a : 0 < p*q := mul_pos s.pos t.pos
  have i : 32 ≤ (32/p)*(32/q) := by
    rw [div_mul_div_comm,le_div_iff₀ a]
    linarith
  have f := e.direct s.dual t.dual (u.dual s t) i
  rw [div_le_iff₀ a] at f
  linarith

theorem GramTest.bounds (e : GramTest) (hp : P.PosSemidef) (hq : Q.PosSemidef)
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

/-- Sufficient test for the original two inclusive inequalities, even
without the equal-prior restriction. The scalar premise is explicit. -/
theorem hgt_V5_six_of_gram_test (e : GramTest) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S))
      (entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))) := by
  simp only [price_entropy]
  exact (e.bounds hp hq tp hr hs tr).entropy_form

theorem hgt_V5_six_countercertificate (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (bad : ¬ Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S))
      (entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S)))) :
    ∃ (x y z t : ℝ) (l r : Spectrum), Pair x y ∧ Pair z t ∧ 32 ≤ h x*h z ∧
      l.Poly x y ∧ r.Poly z t ∧ h (x*z) < l.inner r := by
  have e : ¬ PolyTest := fun u => bad (hgt_V5_six_of_gram_test u.toGram hp hq tp hr hs tr)
  unfold PolyTest at e
  push Not at e
  exact e

end FormalResearch.Quantum.Renyi.Lower.Six
