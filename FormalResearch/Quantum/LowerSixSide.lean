import FormalResearch.Quantum.LowerSixExact

/-!
# A homogeneous interface for the sixth-order estimates

Package just the hypotheses on A,B used in the direct bound.
The normalized dual below satisfies them without needing a
surjectivity theorem for the CQ normalizer.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def mass (A B : Sq ι) := ((A+B)^6).trace.re + ((A-B)^6).trace.re

structure Side (A B : Sq ι) (p : ℝ) : Prop where
  a : A.IsHermitian
  b : B.IsHermitian
  plus : (A+B).PosSemidef
  minus : (A-B).PosSemidef
  norm : (A^6).trace.re = 1
  priceEq : mass A B = 2*p

def Joint (A B : Sq ι) (N E : Sq κ) (r : ℝ) :=
  mass (A ⊗ₖ N) (B ⊗ₖ E) = 2*r

variable {p q r x y : ℝ}

theorem side (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Side (total 6 P Q) (bias 6 P Q) (price P Q) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 6 hp hq
  have n := total_norm 6 (by decide) hp hq tp
  refine ⟨a.isHermitian,b,c,d,n,?_⟩
  rw [mass,sixth_expand,n,price_eq hp hq tp]

theorem joint (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Joint (total 6 P Q) (bias 6 P Q) (total 6 R S) (bias 6 R S)
      (price (xorZero P Q R S) (xorOne P Q R S)) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have e := (side z o t).priceEq
  obtain ⟨g,f⟩ := coordinates_xor 6 hp hq hr hs
  rwa [g,f] at e

theorem Side.price (s : Side A B p) : p = 1+six A B := by
  have e := s.priceEq
  rw [mass,sixth_expand,s.norm] at e
  linarith

theorem Side.cone (s : Side A B p) : Cone A B := cone_of_psd s.a s.b s.plus s.minus

theorem Side.tensor_norm (s : Side A B p) (t : Side N E q) :
    ((A ⊗ₖ N)^6).trace.re = 1 := by
  have a : (A^6).trace = 1 := by
    have e := Complex.conj_eq_iff_re.mp ((trace_conjTranspose _).symm.trans
      (congrArg Matrix.trace (s.a.pow 6).eq))
    rw [s.norm,Complex.ofReal_one] at e
    exact e.symm
  have g : (A ⊗ₖ N)^6 = (A^6) ⊗ₖ (N^6) := by
    simp only [pow_succ,pow_zero,Matrix.one_mul,← mul_kronecker_mul]
  rw [g,trace_kronecker,a,one_mul,t.norm]

theorem Joint.poly (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) :
    r = 1+six (A ⊗ₖ N) (B ⊗ₖ E) := by
  rw [Joint,mass,sixth_expand,s.tensor_norm t] at u
  linarith

theorem Joint.swap (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) :
    Joint N E A B r := by
  have e := u.poly s t
  rw [Joint,mass,sixth_expand,t.tensor_norm s,six_swap t.a t.b s.a s.b,e]

theorem Joint.bound (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (comm : Commute A B ∨ Commute N E) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hx : h x = p) (hy : h y = q) : r ≤ h (x*y) := by
  rw [u.poly s t]
  rcases comm with c|c
  · exact matrix_bound s.a s.b t.a t.b s.norm t.norm s.cone c x0 y0 y1
      (hx.trans s.price) (hy.trans t.price)
  · rw [six_swap s.a s.b t.a t.b,mul_comm]
    exact matrix_bound t.a t.b s.a s.b t.norm s.norm t.cone c y0 x0 x1
      (hy.trans t.price) (hx.trans s.price)

theorem Joint.tight (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (comm : Commute A B ∨ Commute N E) (x0 : 0 < x) (x1 : x < 1) (y0 : 0 < y) (y1 : y < 1)
    (hx : h x = p) (hy : h y = q) (e : r = h (x*y)) : Balanced A B x ∧ Balanced N E y := by
  rw [u.poly s t] at e
  rcases comm with c|c
  · exact matrix_tight s.a s.b t.a t.b s.plus s.minus t.plus t.minus s.norm t.norm
      s.cone c x0 x1 y0 y1 (hx.trans s.price) (hy.trans t.price) e
  · rw [six_swap s.a s.b t.a t.b,mul_comm] at e
    exact (matrix_tight t.a t.b s.a s.b t.plus t.minus s.plus s.minus t.norm s.norm
      t.cone c y0 y1 x0 x1 (hy.trans t.price) (hx.trans s.price) e).symm

theorem Joint.of_shapes (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (i : Balanced A B x) (j : Balanced N E y) : r = h (x*y) := by
  obtain ⟨a,b,c⟩ := moments_of_balanced s.norm i
  obtain ⟨d,e,f⟩ := moments_of_balanced t.norm j
  rw [u.poly s t,projected_tensor s.a s.b i.1,a,b,c,d,e,f,h]
  ring


end FormalResearch.Quantum.Renyi.Lower.Six
