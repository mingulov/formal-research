import FormalResearch.Quantum.LowerMatrix

/-!
# The pure-state pair and its sandwiched coordinates

For a,b nonnegative with a⁴+b⁴=1, use unit vectors
(a²,b²) and (a²,−b²). The equations include a=0 or b=0.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def psc₀ (a b : ℝ) := vecMulVec ![((a^2:ℝ):ℂ),((b^2:ℝ):ℂ)]
  (star ![((a^2:ℝ):ℂ),((b^2:ℝ):ℂ)])
def psc₁ (a b : ℝ) := vecMulVec ![((a^2:ℝ):ℂ),((-b^2:ℝ):ℂ)]
  (star ![((a^2:ℝ):ℂ),((-b^2:ℝ):ℂ)])

variable {a b c : ℝ}

theorem psc_fair (s : a^4+b^4 = 1) : Fair (psc₀ a b) (psc₁ a b) := by
  refine ⟨posSemidef_vecMulVec_self_star _,posSemidef_vecMulVec_self_star _,?_,?_⟩
  · rw [psc₀,mat_outer,mat_trace,show (a^2)^2+(b^2)^2 = 1 by linarith,Complex.ofReal_one]
  · rw [psc₁,mat_outer,mat_trace,show (a^2)^2+(-b^2)^2 = 1 by linarith,Complex.ofReal_one]

theorem psc_sum (a b : ℝ) :
    half (psc₀ a b) + half (psc₁ a b) = mat (a^4) 0 0 (b^4) := by
  rw [half,half,psc₀,psc₁,mat_outer,mat_outer,mat_smul,mat_smul,mat_add]
  congr 1 <;> ring

theorem psc_sub (a b : ℝ) :
    half (psc₀ a b) - half (psc₁ a b) = mat 0 (a^2*b^2) (a^2*b^2) 0 := by
  rw [half,half,psc₀,psc₁,mat_outer,mat_outer,mat_smul,mat_smul,mat_sub]
  congr 1 <;> ring

theorem psc_coordinates (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let P := half (psc₀ a b)
    let Q := half (psc₁ a b)
    total 4 P Q = mat a 0 0 b ∧ ∃ c : ℝ, c^2 = a*b ∧ bias 4 P Q = mat 0 c c 0 := by
  let x := (a^4:ℝ)^(exponent 4)
  let y := (b^4:ℝ)^(exponent 4)
  have ex : a^4*x^2 = a := mat_scale ha
  have ey : b^4*y^2 = b := mat_scale hb
  dsimp only [total,bias,sandwich]
  rw [psc_sum,psc_sub,mat_value (by positivity) (by positivity)]
  constructor
  · rw [mat_mul]
    change mat (x * a^4 + 0*0) (x*0+0*b^4) (0*a^4+y*0) (0*0+y*b^4) *
      mat x 0 0 y = mat a 0 0 b
    rw [mat_mul]
    congr 1 <;> linarith
  · refine ⟨a^2*b^2*x*y,?_,?_⟩
    · linarith [congrArg₂ (· * ·) ex ey]
    · rw [mat_mul,mat_mul]
      unfold x y
      congr 1 <;> ring

theorem psc_moments (h : c^2 = a*b) :
    let A := mat a 0 0 b
    let B := mat 0 c c 0
    u A B = a*b*(a^2+b^2) ∧ v A B = 2*a^2*b^2 ∧ w B = 2*a^2*b^2 := by
  simp only [u,v,w,mat_mul,mat_trace,Complex.ofReal_re]
  have z : c^4 = a^2*b^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,h,mul_pow]
  exact ⟨by linarith [congrArg (fun x => a^2*x) h,congrArg (fun x => b^2*x) h],
    by linarith [congrArg (fun x => a*b*x) h],by linarith⟩

end FormalResearch.Quantum.Renyi.Lower
