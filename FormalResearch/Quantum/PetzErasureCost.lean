import FormalResearch.Quantum.PetzErasure

/-!
# The Petz cost of an erasure experiment

Only the trace of the common orthogonal sector enters the scalar.
Its coefficient is 2^m−2 because it occurs in both input blocks.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {C : Sq ι} {H : ℝ}

theorem cost_erasure (h : OrthogonalStates A B C) (hm : 0 < m)
    (t : (A+C+(B+C)).trace = 1) :
    upK m (cq (A+C) (B+C)) = 1 + ((2:ℝ)^m-2)*C.trace.re := by
  obtain ⟨i,j,k,p,q,r⟩ := h
  have a := root_positive i m
  have b := root_positive j m
  have c := root_positive k m
  have e := orth_root i j p hm
  have f : (root m A+root m B)*((2:ℝ) • root m C) = 0 := by
    rw [Matrix.mul_smul,Matrix.add_mul,orth_root i k q hm,orth_root j k r hm,add_zero,smul_zero]
  have z := perp_reverse (a.add b).isHermitian
    (c.smul (by norm_num : (0:ℝ) ≤ 2)).isHermitian f
  rw [cost_eq m (i.add k) (j.add k),cost,sum_root i k q hm,sum_root j k r hm,
    show root m A + root m C + (root m B + root m C) =
      root m A + root m B + (2:ℝ) • root m C by rw [two_smul]; abel,
    Lower.Six.orth_power f z hm,Lower.Six.orth_power e (perp_reverse a.isHermitian b.isHermitian e) hm,
    smul_pow,root_power i hm,root_power j hm,root_power k hm,
    trace_add,trace_add,trace_smul,Complex.add_re,Complex.add_re,Complex.smul_re,smul_eq_mul]
  have w := congrArg Complex.re t
  simp only [trace_add,Complex.add_re,Complex.one_re] at w
  linarith

def common (m : ℕ) (H : ℝ) := (exp (((m:ℝ)-1)*H)-1)/((2:ℝ)^m-2)

theorem power_gt (hm : 1 < m) : (2:ℝ) < 2^m := by
  simpa using (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hm)

theorem common_range (hm : 1 < m) (l : 0 ≤ H) (r : H ≤ log 2) :
    0 ≤ common m H ∧ common m H ≤ 1/2 := by
  have a : (1:ℝ) < m := by exact_mod_cast hm
  have b := sub_pos.mpr (power_gt hm)
  have f : 1 ≤ exp (((m:ℝ)-1)*H) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) l)
  have g : exp (((m:ℝ)-1)*H) ≤ exp (((m:ℝ)-1)*log 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left r (by linarith))
  rw [sub_mul _ _ (log (2:ℝ)),one_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num)] at g
  exact ⟨div_nonneg (sub_nonneg.mpr f) b.le,(div_le_iff₀ b).mpr (by linarith)⟩

theorem erasure_entropy (h : OrthogonalStates A B C) (hm : 1 < m)
    (t : (A+C+(B+C)).trace = 1) (c : C.trace.re = common m H) :
    up m (cq (A+C) (B+C)) = H := by
  have a : (1:ℝ) < m := by exact_mod_cast hm
  have b := sub_pos.mpr (power_gt hm)
  rw [up,cost_erasure h (by omega) t,c,common,mul_div_cancel₀ _ b.ne',
    add_sub_cancel,Real.log_exp,mul_div_cancel_left₀ _ (by linarith)]


end FormalResearch.Quantum.Renyi.Petz
