import FormalResearch.Quantum.LowerSixBranches
import FormalResearch.Quantum.LowerSixProjected

/-!
# Price bounds for the mixed classical-quantum case

One commuting pair may be either input. All branches may be
singular, and the inputs need not have balanced priors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def price (P Q : Sq ι) := 32*k 6 (cq P Q)

theorem price_eq (hp : P.PosSemidef) (hq : Q.PosSemidef) (t : (P+Q).trace = 1) :
    price P Q = 1+six (total 6 P Q) (bias 6 P Q) := by
  rw [price,sixth_k hp hq t]
  ring

theorem price_range (hp : P.PosSemidef) (hq : Q.PosSemidef) (t : (P+Q).trace = 1) :
    1 ≤ price P Q ∧ price P Q ≤ 32 := by
  obtain ⟨a,b,_⟩ := coordinate_psd 6 hp hq
  rw [price_eq hp hq t]
  have c := cone_six hp hq
  exact ⟨by linarith [c.nonneg a.isHermitian b],
    price_bound a.isHermitian b (total_norm 6 (by decide) hp hq t) c⟩

theorem price_tensor (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    price (xorZero P Q R S) (xorOne P Q R S) =
      1+six (total 6 P Q ⊗ₖ total 6 R S) (bias 6 P Q ⊗ₖ bias 6 R S) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  obtain ⟨e,f⟩ := coordinates_xor 6 hp hq hr hs
  rw [price_eq z o t,e,f]

theorem direct_price (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Commute P Q ∨ Commute R S) :
    price (xorZero P Q R S) (xorOne P Q R S) ≤ h (pick (price P Q)*pick (price R S)) := by
  obtain ⟨i,j⟩ := price_range hp hq tp
  obtain ⟨l,m⟩ := price_range hr hs tr
  obtain ⟨x₀,x₁,hx⟩ := pick_spec i j
  obtain ⟨y₀,y₁,hy⟩ := pick_spec l m
  have an := total_norm 6 (by decide) hp hq tp
  have nn := total_norm 6 (by decide) hr hs tr
  obtain ⟨a,b,_⟩ := coordinate_psd 6 hp hq
  obtain ⟨n,e,_⟩ := coordinate_psd 6 hr hs
  rw [price_tensor hp hq tp hr hs tr]
  have f := hx.trans (price_eq hp hq tp)
  have g := hy.trans (price_eq hr hs tr)
  rcases comm with c|c
  · exact matrix_bound a.isHermitian b n.isHermitian e an nn (cone_six hp hq)
      (normalized_commute c) x₀ y₀ y₁ f g
  · rw [six_swap a.isHermitian b n.isHermitian e,mul_comm]
    exact matrix_bound n.isHermitian e a.isHermitian b nn an (cone_six hr hs)
      (normalized_commute c) y₀ x₀ x₁ g f

def Bounds (p q r : ℝ) :=
  (1 ≤ p ∧ p ≤ 32) ∧ (1 ≤ q ∧ q ≤ 32) ∧ 1 ≤ r ∧
  (32 ≤ p*q → r ≤ h (pick p*pick q)) ∧
  (p*q ≤ 32 → r ≤ p*q*h (pick (32/p)*pick (32/q))/32)

theorem mixed_bounds (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Commute P Q ∨ Commute R S) :
    Bounds (price P Q) (price R S) (price (xorZero P Q R S) (xorOne P Q R S)) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have a := price_range hp hq tp
  have b := price_range hr hs tr
  have c := direct_price hp hq tp hr hs tr comm
  exact ⟨a,b,(price_range z o t).1,fun _ => c,
    fun cut => c.trans (high_price a.1 a.2 b.1 b.2 cut)⟩


end FormalResearch.Quantum.Renyi.Lower.Six
