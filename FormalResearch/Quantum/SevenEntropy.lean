import FormalResearch.Quantum.SevenDual

/-!
# The order-seven binary entropy and its inverse

Natural logs. The inverse uses the branch [0,1/2]. The two
thresholds are inclusive and are exact consequences of the price
formulas, rather than a numerical test on entropies.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def evalH (p : ℝ) := log (p/64)/(-6)
def bin (r : ℝ) := log (r^7 + (1-r)^7)/(-6)
def conv (r s : ℝ) := r*(1-s)+(1-r)*s
def inv (H : ℝ) := (1-Real.sqrt (pick (64*exp (-6*H))))/2

variable {p q r x y : ℝ}

theorem eval_one : evalH 1 = log 2 := by
  have t : log 64 = 6*log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow]
    norm_num
  rw [evalH,Real.log_div (by norm_num) (by norm_num),Real.log_one,t]
  ring

theorem eval_sixtyfour : evalH 64 = 0 := by norm_num [evalH]

theorem eval_order (hp : 0 < p) (hq : 0 < q) :
    evalH p ≤ evalH q ↔ q ≤ p := by
  have t := Real.log_le_log_iff (by positivity : 0 < q/64) (by positivity : 0 < p/64)
  unfold evalH
  constructor
  · intro l
    have e := t.mp (by linarith)
    linarith
  · intro l
    have e := t.mpr (by linarith)
    linarith

theorem eval_mul (hp : 0 < p) (hq : 0 < q) :
    evalH (p*q/64) = evalH p + evalH q := by
  unfold evalH
  rw [show p*q/64/64 = p/64*(q/64) by ring,
    Real.log_mul (by positivity) (by positivity)]
  ring

theorem eval_product (hp : 0 < p) (hq : 0 < q) :
    evalH (p*q) = evalH p + evalH q - log 2 := by
  have e := eval_mul (mul_pos hp hq) (by norm_num : (0:ℝ) < 1)
  rw [mul_one,eval_one,eval_mul hp hq] at e
  linarith

theorem eval_dual (hp : 0 < p) : evalH (64/p) = log 2 - evalH p := by
  have e := eval_mul hp (by positivity : 0 < 64/p)
  rw [mul_div_cancel₀ _ hp.ne',show (64:ℝ)/64 = 1 by norm_num,eval_one] at e
  linarith

theorem recover_price (hp : 0 < p) : 64*exp (-6*evalH p) = p := by
  rw [evalH,show -6*(log (p/64)/(-6)) = log (p/64) by ring,Real.exp_log (by positivity)]
  ring

theorem inv_price (hp : 0 < p) : inv (evalH p) = (1-Real.sqrt (pick p))/2 := by
  rw [inv,recover_price hp]

theorem bin_price (r : ℝ) : bin r = evalH (h ((1-2*r)^2)) := by
  unfold bin evalH h
  rw [show r^7 + (1-r)^7 = (1+21*(1-2*r)^2+35*((1-2*r)^2)^2+7*((1-2*r)^2)^3)/64 by ring]

theorem bin_inv {H : ℝ} (l : 0 ≤ H) (u : H ≤ log 2) :
    0 ≤ inv H ∧ inv H ≤ 1/2 ∧ bin (inv H) = H := by
  let p := 64*exp (-6*H)
  have ep : evalH p = H := by
    rw [evalH,show p/64 = exp (-6*H) by unfold p; ring,Real.log_exp]
    ring
  have pp : 0 < p := by unfold p; positivity
  have a : 1 ≤ p := (eval_order pp (by norm_num)).mp (by rwa [ep,eval_one])
  have b : p ≤ 64 := (eval_order (by norm_num) pp).mp (by rwa [ep,eval_sixtyfour])
  obtain ⟨i,j,k⟩ := pick_spec a b
  rw [← ep,inv_price pp,bin_price,show 1-2*((1-Real.sqrt (pick p))/2) =
    Real.sqrt (pick p) by ring,Real.sq_sqrt i,k]
  have z := Real.sqrt_nonneg (pick p)
  have w := Real.sq_sqrt i
  exact ⟨by nlinarith,by linarith,rfl⟩

theorem inv_bin (a : 0 ≤ r) (b : r ≤ 1/2) : inv (bin r) = r := by
  have t : 0 ≤ 1-2*r := by linarith
  have u : (1-2*r)^2 ≤ 1 := by nlinarith
  rw [bin_price,inv_price (h_pos (sq_nonneg _)),pick_h (sq_nonneg _) u,Real.sqrt_sq t]
  ring

theorem conv_inv (a : 1 ≤ p) (b : p ≤ 64) (c : 1 ≤ q) (d : q ≤ 64) :
    bin (conv (inv (evalH p)) (inv (evalH q))) = evalH (h (pick p * pick q)) := by
  rw [inv_price (by linarith : 0 < p),inv_price (by linarith : 0 < q),bin_price]
  rw [show 1-2*conv ((1-Real.sqrt (pick p))/2) ((1-Real.sqrt (pick q))/2) =
    Real.sqrt (pick p)*Real.sqrt (pick q) by unfold conv; ring,
    mul_pow,Real.sq_sqrt (pick_spec a b).1,Real.sq_sqrt (pick_spec c d).1]
theorem price_entropy (P Q : Sq ι) : entropy 7 (cq P Q) = evalH (price P Q) := by
  norm_num [entropy,evalH,price]


end FormalResearch.Quantum.Renyi.Lower.Seven
