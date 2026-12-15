import FormalResearch.Quantum.SpectralCoordinates
import FormalResearch.Quantum.Averaging
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact mixed-pencil divided difference

Rather than differentiating a matrix-valued logarithm, compute the
finite change of its pairing with the direction. Each scalar difference
is the integral of a derivative on the positive segment from a to b.
The expression remains exact when eigenvalues coincide or t = 0.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set MeasureTheory
open scoped MatrixOrder ComplexOrder

structure UniformAvg extends Avg 0 where
  agree : ∀ f : ℝ → ℝ, ContinuousOn f (Icc (0:ℝ) 1) →
    L f = ∫ u in (0:ℝ)..1, f u

theorem uniform_exists : Nonempty UniformAvg := by
  obtain ⟨m,hm⟩ := avg_exists
  exact ⟨m,hm⟩

theorem Avg.mul (m : Avg 0) (c : ℝ) (f : ℝ → ℝ) :
    c * m.L f = m.L (fun u => c * f u) := (map_smul m.L c f).symm

def interp (a b u : ℝ) := (1-u)*a + u*b

theorem interp_pos {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < interp a b u := by
  rcases hu.2.eq_or_lt with h|h
  · subst u
    simpa [interp] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg hu.1 hb.le)

theorem UniformAvg.log_divided (m : UniformAvg) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a = m.L (fun u => (b-a)/interp a b u) := by
  have hc : ContinuousOn (fun u => (b-a)/interp a b u) (Icc (0:ℝ) 1) := by
    apply ContinuousOn.div continuousOn_const
    · unfold interp
      fun_prop
    · exact fun _ hu => (interp_pos ha hb hu).ne'
  have dh (u) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => log (interp a b v)) ((b-a)/interp a b u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    apply HasDerivAt.log _ (interp_pos ha hb hu).ne'
    convert! (((hasDerivAt_id' u).const_sub 1).mul_const a).add
      ((hasDerivAt_id' u).mul_const b) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt dh
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [m.agree _ hc,h]
  simp [interp]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Sq ι}

def mixed (H K Z : Sq ι) (u : ℝ) := inverseForm (pencil u H K) (vec Z)

def cell (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) (i j : ι) (u : ℝ) :=
  prodRe (coord p q Z i j) (coord p q Z i j) / interp (lam p i) (lam q j) u

theorem cell_formula (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    mixed H K Z u = ∑ j, ∑ i, cell p q Z i j u := by
  obtain ⟨Y,hy⟩ := vec_bijective.surjective ((pencil u H K)⁻¹ *ᵥ vec Z)
  have e : (1-u) • (H*Y) + u • (Y*K) = Z := by
    apply vec_bijective.injective
    rw [← pencil_action,hy,inv_solve (pencil_pos hu p q)]
  have en : mixed H K Z u = (Zᴴ * Y).trace.re := by
    unfold mixed inverseForm
    rw [← hy,star_vec_dotProduct_vec]
  rw [en,coord_pair p q]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have s : (interp (lam p i) (lam q j) u : ℂ) * coord p q Y i j = coord p q Z i j := by
    have eq := congrArg (fun A => coord p q A i j) e
    dsimp only at eq
    rw [coord_add,coord_smul,coord_smul,Matrix.add_apply,Matrix.smul_apply,
      Matrix.smul_apply,Complex.real_smul,Complex.real_smul,coord_left,coord_right] at eq
    rw [← eq,interp,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,add_mul,
      mul_assoc,mul_assoc]
  unfold cell
  rw [eq_div_iff (interp_pos (lam_pos p i) (lam_pos q j) hu).ne',mul_comm,
    ← prodRe_scale,s]

theorem UniformAvg.mixed_sum (m : UniformAvg) (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) :
    m.L (mixed H K Z) = ∑ j, ∑ i, m.L (cell p q Z i j) := by
  have z : m.L (mixed H K Z) = m.L (∑ j, ∑ i, cell p q Z i j) := by
    apply m.toAvg.congr
    intro u hu
    simp only [Finset.sum_apply,cell_formula p q Z hu]
  rw [z]
  simp only [map_sum]

theorem UniformAvg.cell_gradient (m : UniformAvg) (p : H.PosDef) (q : K.PosDef) (Z : Sq ι)
    {t : ℝ} (ht : K-H = t • Z) (i j : ι) :
    prodRe (coord p q Z i j) (coord p q
      (cfc (fun x : ℝ => log x+1) K - cfc (fun x : ℝ => log x+1) H) i j) =
    t * m.L (cell p q Z i j) := by
  have shift := coord_delta p q i j
  rw [ht,coord_smul,Matrix.smul_apply,Complex.real_smul] at shift
  have w := congrArg (prodRe (coord p q Z i j)) shift
  rw [prodRe_scale,prodRe_scale] at w
  rw [coord_sub,Matrix.sub_apply,coord_cfc_right,coord_cfc_left,← sub_mul,
    ← Complex.ofReal_sub,prodRe_scale,add_sub_add_right_eq_sub,
    m.log_divided (lam_pos p i) (lam_pos q j),mul_comm (m.L _),m.toAvg.mul,m.toAvg.mul]
  apply m.toAvg.congr
  intro u _
  unfold cell
  rw [← mul_div_assoc,← mul_div_assoc,w,mul_comm (lam q j - lam p i)]

/-- Directional finite difference of the gradient of Tr(A log A).
This is an exact identity for arbitrary finite complex matrices. -/
theorem UniformAvg.gradient_delta (m : UniformAvg)
    (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) {t : ℝ} (ht : K-H = t • Z) :
    gradient K Z - gradient H Z = t * m.L (mixed H K Z) := by
  unfold gradient
  rw [← Complex.sub_re,← trace_sub,← Matrix.mul_sub,coord_pair p q,m.mixed_sum p q]
  simp only [m.cell_gradient p q Z ht,Finset.mul_sum]

end FormalResearch.Quantum.Erasure
