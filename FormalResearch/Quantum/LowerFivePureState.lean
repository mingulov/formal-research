import FormalResearch.Quantum.LowerMatrix
import FormalResearch.Quantum.FifthMoments

/-!
# Pure-state coordinates at order five

For nonnegative a,b with a⁵+b⁵=1 use two unit vectors
(√(a⁵),±√(b⁵)). The formulas require no nonzero hypothesis.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def amp (a : ℝ) := Real.sqrt (a^5)

def psc₀ (a b : ℝ) := vecMulVec ![(amp a:ℂ),(amp b:ℂ)]
  (star ![(amp a:ℂ),(amp b:ℂ)])
def psc₁ (a b : ℝ) := vecMulVec ![(amp a:ℂ),((-amp b:ℝ):ℂ)]
  (star ![(amp a:ℂ),((-amp b:ℝ):ℂ)])

variable {a b c : ℝ}

theorem amp_sq (ha : 0 ≤ a) : amp a^2 = a^5 := Real.sq_sqrt (by positivity)

theorem psc_fair (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a^5+b^5 = 1) : Fair (psc₀ a b) (psc₁ a b) := by
  refine ⟨posSemidef_vecMulVec_self_star _,posSemidef_vecMulVec_self_star _,?_,?_⟩
  · rw [psc₀,mat_outer,mat_trace,amp_sq ha,amp_sq hb,s,Complex.ofReal_one]
  · rw [psc₁,mat_outer,mat_trace,neg_sq,amp_sq ha,amp_sq hb,s,Complex.ofReal_one]

theorem psc_sum (ha : 0 ≤ a) (hb : 0 ≤ b) :
    half (psc₀ a b) + half (psc₁ a b) = mat (a^5) 0 0 (b^5) := by
  rw [half,half,psc₀,psc₁,mat_outer,mat_outer,mat_smul,mat_smul,mat_add,neg_sq,
    amp_sq ha,amp_sq hb]
  congr 1 <;> ring

theorem psc_sub (a b : ℝ) :
    half (psc₀ a b) - half (psc₁ a b) = mat 0 (amp a*amp b) (amp a*amp b) 0 := by
  rw [half,half,psc₀,psc₁,mat_outer,mat_outer,mat_smul,mat_smul,mat_sub]
  congr 1 <;> ring

theorem mat_scale {a : ℝ} (ha : 0 ≤ a) :
    a^5 * ((a^5)^(exponent 5))^2 = a := by
  rcases ha.eq_or_lt with q|q
  · rw [← q]
    norm_num
  rw [← Real.rpow_natCast_mul ha,← Real.rpow_mul_natCast ha]
  conv_lhs => lhs; rw [← Real.rpow_natCast]
  rw [← Real.rpow_add q,show (↑(5:ℕ):ℝ) + (↑(5:ℕ)*exponent 5)*↑(2:ℕ) = 1 by
    norm_num [exponent],Real.rpow_one]

theorem psc_coordinates (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let P := half (psc₀ a b)
    let Q := half (psc₁ a b)
    total 5 P Q = mat a 0 0 b ∧ ∃ c : ℝ, c^2 = a*b ∧ bias 5 P Q = mat 0 c c 0 := by
  let x := (a^5:ℝ)^(exponent 5)
  let y := (b^5:ℝ)^(exponent 5)
  have ex : a^5*x^2 = a := mat_scale ha
  have ey : b^5*y^2 = b := mat_scale hb
  dsimp only [total,bias,sandwich]
  rw [psc_sum ha hb,psc_sub,mat_value (by positivity) (by positivity)]
  constructor
  · rw [mat_mul]
    change mat (x * a^5 + 0*0) (x*0+0*b^5) (0*a^5+y*0) (0*0+y*b^5) *
      mat x 0 0 y = mat a 0 0 b
    rw [mat_mul]
    congr 1 <;> linarith
  · refine ⟨amp a*amp b*x*y,?_,?_⟩
    · simp only [mul_pow,amp_sq ha,amp_sq hb]
      linarith [congrArg₂ (· * ·) ex ey]
    · rw [mat_mul,mat_mul]
      unfold x y
      congr 1 <;> ring

theorem psc_moments (h : c^2 = a*b) :
    let A := mat a 0 0 b
    let B := mat 0 c c 0
    x A B = a*b*(a^3+b^3) ∧ y A B = a^2*b^2*(a+b) ∧ z A B = a^2*b^2*(a+b) := by
  simp only [x,y,z,mat_mul,mat_trace,Complex.ofReal_re]
  have z : c^4 = a^2*b^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,h,mul_pow]
  exact ⟨by linarith [congrArg (fun x => a^3*x) h,congrArg (fun x => b^3*x) h],
    by linarith [congrArg (fun x => a*b*(a+b)*x) h],by linarith [congrArg (fun x => (a+b)*x) z]⟩

end FormalResearch.Quantum.Renyi.Lower.Five
