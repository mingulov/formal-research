import FormalResearch.Quantum.LowerSector

/-!
# From a quantum pair to the two scalar comparisons

The comparisons concern p = 8K, so the final entropy inequalities
reverse on taking the negative logarithm. Both thresholds include
the boundary where the two extremal expressions agree.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def pick (p : ℝ) := Real.sqrt (8+p)-3

theorem pick_spec {p : ℝ} (a : 1 ≤ p) (b : p ≤ 8) :
    0 ≤ pick p ∧ pick p ≤ 1 ∧ h (pick p) = p := by
  have t := Real.sq_sqrt (by linarith : 0 ≤ 8+p)
  have f := Real.sqrt_nonneg (8+p)
  unfold pick h
  constructor
  · nlinarith
  constructor
  · nlinarith
  · linarith

variable {p q r d e f g : ℝ}

theorem Feasible.parameters (s : Feasible p d e) : Pair (pick p) (pick (8/p)) := by
  obtain ⟨a,b,c⟩ := pick_spec s.low s.high
  obtain ⟨i,j,k⟩ := pick_spec s.dual.low s.dual.high
  exact ⟨a,b,i,j,by rw [c,k,mul_div_cancel₀ _ (by linarith [s.low] : p ≠ 0)]⟩

def Bounds (p q r : ℝ) :=
  (1 ≤ p ∧ p ≤ 8) ∧ (1 ≤ q ∧ q ≤ 8) ∧ 1 ≤ r ∧
  (8 ≤ p*q → r ≤ h (pick p*pick q)) ∧
  (p*q ≤ 8 → r ≤ p*q*h (pick (8/p)*pick (8/q))/8)

theorem scalar_bounds (s : Feasible p d e) (t : Feasible q f g) (hr : 1 ≤ r)
    (m : 7*(r-1) = (p-1)*(q-1)+rawGap d e f g) :
    Bounds p q r := by
  have a := s.parameters
  have b := t.parameters
  have x := (pick_spec s.low s.high).2.2
  have z := (pick_spec t.low t.high).2.2
  have i : Feasible (h (pick p)) d e := x.symm ▸ s
  have j : Feasible (h (pick q)) f g := z.symm ▸ t
  have k : 7*(r-1) = (h (pick p)-1)*(h (pick q)-1)+rawGap d e f g := by rwa [x,z]
  refine ⟨⟨s.low,s.high⟩,⟨t.low,t.high⟩,hr,?_,?_⟩
  · intro l
    exact a.scaled_bsc b i j k (by rwa [x,z])
  · intro l
    have e := a.scaled_psc b i j k (by rwa [x,z])
    rwa [x,z] at e

def price (P Q : Sq ι) := 8*k 4 (cq P Q)

theorem price_eq (hp : P.PosSemidef) (hq : Q.PosSemidef) (t : (P+Q).trace = 1) :
    price P Q = 1+moment (total 4 P Q) (bias 4 P Q) := by
  rw [price,fourth_k hp hq t]
  ring

theorem price_feasible (hp : P.PosSemidef) (hq : Q.PosSemidef) (t : (P+Q).trace = 1) :
    let A := total 4 P Q
    let B := bias 4 P Q
    Feasible (price P Q) (u A B-v A B) (v A B-w B) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 4 hp hq
  rw [price_eq hp hq t]
  apply feasible a b c d
  simpa only [w,pow_succ,pow_zero,Matrix.one_mul] using total_norm 4 (by decide) hp hq t

omit [DecidableEq ι] [DecidableEq κ] in
theorem raw_gap_eq (A B : Sq ι) (N E : Sq κ) :
    gap A B N E =
      rawGap (u A B-v A B) (v A B-w B) (u N E-v N E) (v N E-w E) := by
  unfold gap rawGap
  ring

theorem quantum_bounds (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Bounds (price P Q) (price R S) (price (xorZero P Q R S) (xorOne P Q R S)) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  refine scalar_bounds (price_feasible hp hq tp) (price_feasible hr hs tr)
    (price_feasible z o t).low ?_
  have e := quartic_gap hp hq tp hr hs tr
  rw [raw_gap_eq,becFour] at e
  unfold price
  linear_combination 56*e

end FormalResearch.Quantum.Renyi.Lower
