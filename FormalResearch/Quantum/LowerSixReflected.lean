import FormalResearch.Quantum.LowerSixDual

/-!
# The complementary branch for one reflected input

Apply the direct bound after transforming both inputs. A single
commuting pair in the doubled picture suffices. In particular either
channel may be pure-state, with a fully quantum partner.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r : ℝ}

theorem dual_parameters_spec (a : 1 ≤ p) (b : p ≤ 32) :
    0 ≤ pick (32/p) ∧ pick (32/p) ≤ 1 ∧ h (pick (32/p)) = 32/p :=
  ⟨(dual_parameters a b).y0,(dual_parameters a b).y1,
    by rw [(dual_parameters a b).dual,(pick_spec a b).2.2]⟩

theorem dual_compare (a : 1 ≤ p) (b : p ≤ 32) (c : 1 ≤ q) (d : q ≤ 32)
    (cut : 32 ≤ p*q) :
    p*q*h (pick (32/p)*pick (32/q))/32 ≤ h (pick p * pick q) := by
  have i := dual_parameters a b
  have j := dual_parameters c d
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have eq : h (pick (32/p))*h (pick (32/q)) = 32*32/(p*q) := by
    rw [i.dual,j.dual,(pick_spec a b).2.2,(pick_spec c d).2.2,div_mul_div_comm]
  have k := i.flip.compare j.flip (by rw [eq,div_le_iff₀ (by positivity)]; linarith)
  rw [eq] at k
  field_simp at k
  linarith

theorem Joint.reflected (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (e : Commute (diagDual A B) (biasDual A B) ∨ Commute (diagDual N E) (biasDual N E))
    (a : 1 ≤ p) (b : p ≤ 32) (c : 1 ≤ q) (d : q ≤ 32) :
    r ≤ p*q*h (pick (32/p)*pick (32/q))/32 := by
  obtain ⟨x₀,x₁,hx⟩ := dual_parameters_spec a b
  obtain ⟨y₀,y₁,hy⟩ := dual_parameters_spec c d
  have k := (u.dual s t).bound s.dual t.dual
    (e.imp (fun g => (g.smul_left _).smul_right _) (fun g => (g.smul_left _).smul_right _))
    x₀ x₁ y₀ y₁ hx hy
  rw [div_le_iff₀ (mul_pos s.pos t.pos)] at k
  linarith

theorem reflected_price (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Reflects P Q ∨ Reflects R S) :
    price (xorZero P Q R S) (xorOne P Q R S) ≤
      price P Q*price R S*h (pick (32/price P Q)*pick (32/price R S))/32 := by
  obtain ⟨a,b⟩ := price_range hp hq tp
  obtain ⟨c,d⟩ := price_range hr hs tr
  exact (joint hp hq tp hr hs tr).reflected (side hp hq tp) (side hr hs tr) comm a b c d

theorem reflected_bounds (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Reflects P Q ∨ Reflects R S) :
    Bounds (price P Q) (price R S) (price (xorZero P Q R S) (xorOne P Q R S)) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have a := price_range hp hq tp
  have b := price_range hr hs tr
  have c := reflected_price hp hq tp hr hs tr comm
  exact ⟨a,b,(price_range z o t).1,
    fun cut => c.trans (dual_compare a.1 a.2 b.1 b.2 cut),fun _ => c⟩

theorem arbitrary_reflected (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Reflects P Q ∨ Reflects R S) :
    Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S))
      (entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))) := by
  simp only [price_entropy]
  exact (reflected_bounds hp hq tp hr hs tr comm).entropy_form

theorem hgt_V5_six_pure
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1)
    (pure : (PureState P ∧ PureState Q) ∨ (PureState R ∧ PureState S)) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let H := entropy 6 (cq p q)
    let G := entropy 6 (cq r s)
    let Z := entropy 6 (cq (xorZero p q r s) (xorOne p q r s))
    (H+G ≤ log 2 → bin (conv (inv H) (inv G)) ≤ Z) ∧
    (log 2 ≤ H+G → H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))) ≤ Z) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  exact arbitrary_reflected (hp.smul h) (hq.smul h) (fair_trace tp tq)
    (hr.smul h) (hs.smul h) (fair_trace tr ts)
    (pure.imp (fun e => pure_reflects hp hq e.1 e.2 tp tq)
      (fun e => pure_reflects hr hs e.1 e.2 tr ts))


end FormalResearch.Quantum.Renyi.Lower.Six
