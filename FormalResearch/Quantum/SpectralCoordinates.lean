import FormalResearch.Quantum.Classicalization
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Scalar calculus in two independent eigenbases

For positive definite H,K set [Z] = U_H* Z U_K. The bases may be
unrelated. The matrix logarithm and the two-sided Sylvester equation
both reduce to scalar identities in these coordinates. No derivatives
of eigenvalues or eigenvectors are taken.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Sq ι}

def entropyTrace (A : Sq ι) : ℝ := (cfc (fun x : ℝ => x * log x) A).trace.re

def gradient (A Z : Sq ι) : ℝ := (Zᴴ * cfc (fun x : ℝ => log x + 1) A).trace.re

def prodRe (z w : ℂ) : ℝ := (star z * w).re

theorem prodRe_scale (r : ℝ) (z w : ℂ) :
    prodRe z ((r:ℂ)*w) = r * prodRe z w := by
  unfold prodRe
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem prodRe_scale_left (r : ℝ) (z w : ℂ) :
    prodRe ((r:ℂ)*z) w = r * prodRe z w := by
  unfold prodRe
  rw [Complex.star_def,map_mul,Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul]

theorem prodRe_nonneg (z : ℂ) : 0 ≤ prodRe z z := by
  unfold prodRe
  rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

def unitaryOf (h : H.PosDef) : Sq ι := h.isHermitian.eigenvectorUnitary

def lam (h : H.PosDef) (i : ι) := h.isHermitian.eigenvalues i

theorem lam_pos (h : H.PosDef) (i : ι) : 0 < lam h i := h.eigenvalues_pos i

theorem unitary_left (h : H.PosDef) : (unitaryOf h)ᴴ * unitaryOf h = 1 :=
  Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary

theorem unitary_right (h : H.PosDef) : unitaryOf h * (unitaryOf h)ᴴ = 1 :=
  Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary

def coord (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) : Sq ι :=
  (unitaryOf p)ᴴ * Z * unitaryOf q

theorem coord_sub (p : H.PosDef) (q : K.PosDef) (Z Y : Sq ι) :
    coord p q (Z-Y) = coord p q Z - coord p q Y := by
  unfold coord
  rw [Matrix.mul_sub,Matrix.sub_mul]

theorem coord_add (p : H.PosDef) (q : K.PosDef) (Z Y : Sq ι) :
    coord p q (Z+Y) = coord p q Z + coord p q Y := by
  unfold coord
  rw [Matrix.mul_add,Matrix.add_mul]

theorem coord_smul (p : H.PosDef) (q : K.PosDef) (r : ℝ) (Z : Sq ι) :
    coord p q (r • Z) = r • coord p q Z := by
  unfold coord
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem coord_pair (p : H.PosDef) (q : K.PosDef) (Z W : Sq ι) :
    (Zᴴ * W).trace.re = ∑ j, ∑ i, prodRe (coord p q Z i j) (coord p q W i j) := by
  have inv : ((coord p q Z)ᴴ * coord p q W).trace = (Zᴴ * W).trace := by
    let V := unitaryOf q
    let U := unitaryOf p
    have ru : U*Uᴴ = 1 := unitary_right p
    have rv : V*Vᴴ = 1 := unitary_right q
    change ((Uᴴ*Z*V)ᴴ * (Uᴴ*W*V)).trace = _
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,ru,Matrix.one_mul,trace_mul_comm,Matrix.mul_assoc,
      Matrix.mul_assoc,rv,Matrix.mul_one]
  rw [← inv]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,prodRe]

theorem left_diag (p : H.PosDef) :
    (unitaryOf p)ᴴ * H = diagonal (fun i => (lam p i:ℂ)) * (unitaryOf p)ᴴ := by
  have v := p.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at v
  change (unitaryOf p)ᴴ * H * unitaryOf p = diagonal (fun i => (lam p i:ℂ)) at v
  rw [← v,Matrix.mul_assoc _ (unitaryOf p),unitary_right,Matrix.mul_one]

theorem right_diag (p : H.PosDef) :
    H * unitaryOf p = unitaryOf p * diagonal (fun i => (lam p i:ℂ)) := by
  have v := p.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at v
  change (unitaryOf p)ᴴ * H * unitaryOf p = diagonal (fun i => (lam p i:ℂ)) at v
  rw [← v,← Matrix.mul_assoc,← Matrix.mul_assoc,unitary_right,Matrix.one_mul]

theorem coord_left (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) (i j : ι) :
    coord p q (H * Z) i j = (lam p i:ℂ) * coord p q Z i j := by
  unfold coord
  rw [← Matrix.mul_assoc _ H,left_diag p,Matrix.mul_assoc,Matrix.mul_assoc,
    diagonal_mul,Matrix.mul_assoc]

theorem coord_right (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) (i j : ι) :
    coord p q (Z * K) i j = (lam q j:ℂ) * coord p q Z i j := by
  unfold coord
  rw [Matrix.mul_assoc,Matrix.mul_assoc,right_diag q]
  simp only [← Matrix.mul_assoc]
  rw [mul_diagonal,mul_comm]

theorem cfc_factor (p : H.PosDef) (f : ℝ → ℝ) :
    cfc f H = unitaryOf p * diagonal (fun i => (f (lam p i):ℂ)) * (unitaryOf p)ᴴ := by
  rw [p.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  rfl

theorem coord_cfc_left (p : H.PosDef) (q : K.PosDef) (f : ℝ → ℝ) (i j : ι) :
    coord p q (cfc f H) i j = (f (lam p i):ℂ) * coord p q 1 i j := by
  unfold coord
  rw [cfc_factor p,← Matrix.mul_assoc,← Matrix.mul_assoc,unitary_left,Matrix.one_mul,
    Matrix.mul_assoc,diagonal_mul,Matrix.mul_one]

theorem coord_cfc_right (p : H.PosDef) (q : K.PosDef) (f : ℝ → ℝ) (i j : ι) :
    coord p q (cfc f K) i j = (f (lam q j):ℂ) * coord p q 1 i j := by
  unfold coord
  rw [cfc_factor q,Matrix.mul_assoc,Matrix.mul_assoc _ (unitaryOf q)ᴴ,unitary_left,
    Matrix.mul_one,← Matrix.mul_assoc,mul_diagonal,Matrix.mul_one,mul_comm]

theorem coord_delta (p : H.PosDef) (q : K.PosDef) (i j : ι) :
    coord p q (K-H) i j = ((lam q j - lam p i : ℝ):ℂ) * coord p q 1 i j := by
  have h := coord_left p q 1 i j
  have k := coord_right p q 1 i j
  rw [Matrix.mul_one] at h
  rw [Matrix.one_mul] at k
  rw [coord_sub,Matrix.sub_apply,k,h,Complex.ofReal_sub,sub_mul]

theorem tangent_scalar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a) * (log a+1) ≤ b*log b - a*log a := by
  have v := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at v
  have z := mul_le_mul_of_nonneg_right v hb.le
  simp only [sub_mul,div_mul_cancel₀ _ hb.ne'] at z
  linarith

/-- Klein supporting hyperplane inequality, without simultaneous
diagonalization or a matrix convexity assumption. -/
theorem entropy_tangent (p : H.PosDef) (q : K.PosDef) :
    gradient H (K-H) ≤ entropyTrace K - entropyTrace H := by
  let f (x : ℝ) := x * log x
  have e : entropyTrace K - entropyTrace H =
      ((1:Sq ι)ᴴ * (cfc f K - cfc f H)).trace.re := by
    rw [conjTranspose_one,Matrix.one_mul,trace_sub,Complex.sub_re]
    rfl
  rw [e,gradient,coord_pair p q,coord_pair p q,coord_sub p q (cfc f K)]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.sub_apply,coord_cfc_right,coord_cfc_left,coord_cfc_left,coord_delta,
    ← sub_mul,← Complex.ofReal_sub,prodRe_scale_left,prodRe_scale,prodRe_scale]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tangent_scalar (lam_pos p i) (lam_pos q j))
    (prodRe_nonneg _)

end FormalResearch.Quantum.Erasure
