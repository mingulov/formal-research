import FormalResearch.Quantum.ErasureDeficit
import FormalResearch.Quantum.ScalarRemainder

/-!
# Quantitative slack in the noncommuting case

The moment expression below is for a support restriction, as in §1 of
the source: both marginals are positive definite. The subnormalized
states need not be. No assumption on how the spectral frames are chosen
is needed. The bound holds for every admissible family of pointwise laws.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D : Sq ι} {N E : Sq κ}

theorem Avg.sum_two {a : ℝ} (m : Avg a) (f g : ℝ → ℝ) :
    m.L f + m.L g = m.L (fun u => f u + g u) := (map_add m.L f g).symm

def UniformAvg.momentGap (m : UniformAvg) (p : Laws M D) := (m.law p).L defect

theorem UniformAvg.gap_formula (m : UniformAvg) (p : Laws M D) :
    m.momentGap p = (m.law p).L (fun x => x^2) - (m.law p).L (fun x => x^4) := by
  rw [momentGap,← map_sub]
  apply (m.law p).congr
  intro x _
  rw [Pi.sub_apply,defect]
  ring

theorem UniformAvg.gap_nonneg (m : UniformAvg) (p : Laws M D) : 0 ≤ m.momentGap p :=
  (m.law p).nonneg defect_cont.continuousOn (fun _ hx => defect_nonneg hx)

theorem UniformAvg.attenuation_remainder (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    h t * deficit M D + tailMass/2 * defect t * m.momentGap p ≤
      log 2 * deficit M (t • D) := by
  have one := m.representation p hm hp hn (t:=1) ⟨by norm_num,le_rfl⟩
  simp only [one_smul,one_mul] at one
  rw [one,m.representation p hm hp hn ht,momentGap,(m.law p).mul,
    (m.law p).mul,(m.law p).sum_two,(m.law p).mul]
  exact (m.law p).mono
    ((continuous_const.mul h_cont).add (continuous_const.mul defect_cont)).continuousOn
    (continuous_const.mul (h_cont.comp (continuous_const.mul continuous_id'))).continuousOn
    (fun _ hx => h_remainder ht hx)

/-- Quantitative §3, multiplied by ln 2. -/
theorem UniformAvg.quantitative_erasure (m : UniformAvg) (p : Laws M D) (q : Laws N E)
    (hm : M.PosDef) (tm : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosDef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    deficit M D * deficit N E + tailMass/2 * m.momentGap p * m.momentGap q ≤
      log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  have one := m.representation p hm hp hn (t:=1) ⟨by norm_num,le_rfl⟩
  simp only [one_smul,one_mul] at one
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.classicalization p hm tm hp hn
    ha.posSemidef hb hc) (Real.log_pos (by norm_num)).le)
  rw [one,mul_comm ((m.law p).L _),mul_right_comm _ (m.momentGap p),
    show m.momentGap p = (m.law p).L defect by rfl,
    (m.law p).mul,(m.law p).mul,(m.law p).sum_two,(m.law p).mul]
  apply (m.law p).mono
    ((continuous_const.mul h_cont).add (continuous_const.mul defect_cont)).continuousOn
    (continuousOn_const.mul (attenuation_cont ha hb hc))
  intro x hx
  change deficit N E * h x + tailMass/2 * m.momentGap q * defect x ≤ log 2 * deficit N (x • E)
  rw [mul_comm (deficit N E),mul_right_comm _ (m.momentGap q)]
  exact m.attenuation_remainder q ha hb hc hx

theorem UniformAvg.equality_gap (m : UniformAvg) (p : Laws M D) (q : Laws N E)
    (hm : M.PosDef) (tm : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosDef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (eq : deficit M D * deficit N E = log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E)) :
    m.momentGap p = 0 ∨ m.momentGap q = 0 := by
  by_contra! hne
  have a := (m.gap_nonneg p).lt_of_ne (Ne.symm hne.1)
  have b := (m.gap_nonneg q).lt_of_ne (Ne.symm hne.2)
  have g := mul_pos (mul_pos (half_pos tailMass_pos) a) b
  linarith only [g,eq,m.quantitative_erasure p q hm tm hp hn ha hb hc]

end FormalResearch.Quantum.Erasure
