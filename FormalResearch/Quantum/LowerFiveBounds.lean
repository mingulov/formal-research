import FormalResearch.Quantum.LowerFiveSector

/-!
# From a quantum pair to the two scalar comparisons

The comparisons concern p = 16K, so the final entropy inequalities
reverse on taking the negative logarithm. Both thresholds include
the boundary where the two extremal expressions agree.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def pick (p : ℝ) := Real.sqrt ((4+p)/5)-1

theorem pick_spec {p : ℝ} (a : 1 ≤ p) (b : p ≤ 16) :
    0 ≤ pick p ∧ pick p ≤ 1 ∧ h (pick p) = p := by
  have t := Real.sq_sqrt (by linarith : 0 ≤ (4+p)/5)
  have f := Real.sqrt_nonneg ((4+p)/5)
  unfold pick h
  constructor
  · nlinarith
  constructor
  · nlinarith
  · linarith

variable {p q r d e f g : ℝ}

theorem Feasible.parameters (s : Feasible p d e) : Pair (pick p) (pick (16/p)) := by
  obtain ⟨a,b,c⟩ := pick_spec s.low s.high
  obtain ⟨i,j,k⟩ := pick_spec s.dual.low s.dual.high
  exact ⟨a,b,i,j,by rw [c,k,mul_div_cancel₀ _ (by linarith [s.low] : p ≠ 0)]⟩

def Bounds (p q r : ℝ) :=
  (1 ≤ p ∧ p ≤ 16) ∧ (1 ≤ q ∧ q ≤ 16) ∧ 1 ≤ r ∧
  (16 ≤ p*q → r ≤ h (pick p*pick q)) ∧
  (p*q ≤ 16 → r ≤ p*q*h (pick (16/p)*pick (16/q))/16)

theorem scalar_bounds (s : Feasible p d e) (t : Feasible q f g) (hr : 1 ≤ r)
    (m : 15*(r-1) = (p-1)*(q-1)+25*rawGap d e f g) :
    Bounds p q r := by
  have a := s.parameters
  have b := t.parameters
  have x := (pick_spec s.low s.high).2.2
  have z := (pick_spec t.low t.high).2.2
  have i : Feasible (h (pick p)) d e := x.symm ▸ s
  have j : Feasible (h (pick q)) f g := z.symm ▸ t
  have k : 15*(r-1) = (h (pick p)-1)*(h (pick q)-1)+25*rawGap d e f g := by rwa [x,z]
  refine ⟨⟨s.low,s.high⟩,⟨t.low,t.high⟩,hr,?_,?_⟩
  · intro l
    exact a.scaled_bsc b i j k (by rwa [x,z])
  · intro l
    have e := a.scaled_psc b i j k (by rwa [x,z])
    rwa [x,z] at e

def price (P Q : Sq ι) := 16*k 5 (cq P Q)

theorem price_eq (hp : P.PosSemidef) (hq : Q.PosSemidef) (t : (P+Q).trace = 1) :
    price P Q = 1+5*five (total 5 P Q) (bias 5 P Q) := by
  rw [price,fifth_k hp hq t]
  ring

theorem price_feasible (hp : P.PosSemidef) (hq : Q.PosSemidef) (t : (P+Q).trace = 1) :
    let A := total 5 P Q
    let B := bias 5 P Q
    Feasible (price P Q) (x A B-y A B) (y A B-z A B) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 5 hp hq
  rw [price_eq hp hq t]
  apply feasible a b c d
  exact total_norm 5 (by decide) hp hq t

omit [DecidableEq ι] [DecidableEq κ] in
theorem raw_gap_eq (A B : Sq ι) (N E : Sq κ) :
    fifthGap A B N E =
      rawGap (x A B-y A B) (y A B-z A B) (x N E-y N E) (y N E-z N E) := by
  unfold fifthGap rawGap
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
  have e := fifth_gap hp hq tp hr hs tr
  rw [raw_gap_eq,becFive] at e
  unfold price
  linear_combination 240*e

end FormalResearch.Quantum.Renyi.Lower.Five
