import FormalResearch.Quantum.LowerSixPurePrice

/-!
# Pure-state coordinates at order six

For nonnegative a,b with a⁶+b⁶=1 use two unit vectors
(√(a⁶),±√(b⁶)). The formulas require no nonzero hypothesis.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def amp (a : ℝ) := Real.sqrt (a^6)

def psc₀ (a b : ℝ) := vecMulVec ![(amp a:ℂ),(amp b:ℂ)]
  (star ![(amp a:ℂ),(amp b:ℂ)])
def psc₁ (a b : ℝ) := vecMulVec ![(amp a:ℂ),((-amp b:ℝ):ℂ)]
  (star ![(amp a:ℂ),((-amp b:ℝ):ℂ)])

variable {a b c : ℝ}

theorem amp_sq (_ha : 0 ≤ a) : amp a^2 = a^6 := Real.sq_sqrt (by positivity)

theorem psc_fair (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a^6+b^6 = 1) : Fair (psc₀ a b) (psc₁ a b) := by
  refine ⟨posSemidef_vecMulVec_self_star _,posSemidef_vecMulVec_self_star _,?_,?_⟩
  · rw [psc₀,mat_outer,mat_trace,amp_sq ha,amp_sq hb,s,Complex.ofReal_one]
  · rw [psc₁,mat_outer,mat_trace,neg_sq,amp_sq ha,amp_sq hb,s,Complex.ofReal_one]

theorem psc_sum (ha : 0 ≤ a) (hb : 0 ≤ b) :
    half (psc₀ a b) + half (psc₁ a b) = mat (a^6) 0 0 (b^6) := by
  rw [half,half,psc₀,psc₁,mat_outer,mat_outer,mat_smul,mat_smul,mat_add,neg_sq,
    amp_sq ha,amp_sq hb]
  congr 1 <;> ring

theorem mat_scale {a : ℝ} (ha : 0 ≤ a) :
    a^6 * ((a^6)^(exponent 6))^2 = a := by
  rcases ha.eq_or_lt with q|q
  · rw [← q]
    norm_num
  rw [← Real.rpow_natCast_mul ha,← Real.rpow_mul_natCast ha]
  conv_lhs => lhs; rw [← Real.rpow_natCast]
  rw [← Real.rpow_add q,show (↑(6:ℕ):ℝ) + (↑(6:ℕ)*exponent 6)*↑(2:ℕ) = 1 by
    norm_num [exponent],Real.rpow_one]

theorem psc_coordinates (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let P := half (psc₀ a b)
    let Q := half (psc₁ a b)
    total 6 P Q = mat a 0 0 b := by
  let x := (a^6:ℝ)^(exponent 6)
  let y := (b^6:ℝ)^(exponent 6)
  have ex : a^6*x^2 = a := mat_scale ha
  have ey : b^6*y^2 = b := mat_scale hb
  dsimp only [total,Renyi.sandwich]
  rw [psc_sum ha hb,mat_value (by positivity) (by positivity),mat_mul]
  change mat (x * a^6 + 0*0) (x*0+0*b^6) (0*a^6+y*0) (0*0+y*b^6) *
    mat x 0 0 y = mat a 0 0 b
  rw [mat_mul]
  congr 1 <;> linarith

variable {r : ℝ}

def factor (r : ℝ) := (1/(r^6+(1-r)^6))^((1:ℝ)/6)
def firstAmp (r : ℝ) := factor r*(1-r)
def secondAmp (r : ℝ) := factor r*r

theorem factor_norm (_a : 0 ≤ r) (b : r ≤ 1/2) : factor r^6 * (r^6+(1-r)^6) = 1 := by
  have t : 0 < 1-r := by linarith
  have k : 0 < r^6+(1-r)^6 := by positivity
  rw [factor,← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/6*↑(6:ℕ) = 1 by norm_num,
    Real.rpow_one]
  field_simp

theorem amps (a : 0 ≤ r) (b : r ≤ 1/2) :
    0 ≤ firstAmp r ∧ 0 ≤ secondAmp r ∧ firstAmp r^6+secondAmp r^6 = 1 := by
  have t : 0 < 1-r := by linarith
  have k : 0 ≤ factor r := by unfold factor; positivity
  unfold firstAmp secondAmp
  exact ⟨by positivity,by positivity,by linarith [factor_norm a b]⟩

theorem psc_model (l : 0 ≤ r) (u : r ≤ 1/2) :
    let P := half (psc₀ (firstAmp r) (secondAmp r))
    let Q := half (psc₁ (firstAmp r) (secondAmp r))
    entropy 6 (cq P Q) = log 2-bin r := by
  obtain ⟨a,b,c⟩ := amps l u
  have k := factor_norm l u
  have hx : 0 < h ((1-2*r)^2) := h_pos (sq_nonneg _)
  have he : (firstAmp r+secondAmp r)^6 = 32/h ((1-2*r)^2) := by
    rw [eq_div_iff hx.ne',firstAmp,secondAmp,h]
    linarith
  dsimp only
  rw [price_entropy,pure_price (psc_fair a b c) ⟨_,rfl⟩ ⟨_,rfl⟩,psc_coordinates a b,
    mat_trace,Complex.ofReal_re,he,eval_dual hx,bin_price]

theorem psc_exists {H : ℝ} (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), Fair P Q ∧ PureState P ∧ PureState Q ∧
      entropy 6 (cq (half P) (half Q)) = H := by
  obtain ⟨l,r,h⟩ := bin_inv (sub_nonneg.mpr b) (sub_le_self (log 2) a)
  obtain ⟨al,ar,norm⟩ := amps l r
  exact ⟨_,_,psc_fair al ar norm,⟨_,rfl⟩,⟨_,rfl⟩,(psc_model l r).trans (by rw [h]; ring)⟩


end FormalResearch.Quantum.Renyi.Lower.Six
