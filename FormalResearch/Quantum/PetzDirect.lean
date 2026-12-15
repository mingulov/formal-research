import FormalResearch.Quantum.PetzSmall

/-!
# Classically flagged sums of unequal dimensions

Use an actual direct sum of Hilbert spaces, including zero-scaled
blocks. The Petz roots split by uniqueness of positive roots.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def direct (P : Sq ι) (R : Sq κ) : Sq (ι ⊕ κ) := fromBlocks P 0 0 R

section
omit [DecidableEq ι] [DecidableEq κ]

theorem direct_pos (hp : P.PosSemidef) (hr : R.PosSemidef) :
    (direct P R).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.isHermitian.fromBlocks
    conjTranspose_zero hr.isHermitian,?_⟩
  intro x
  have e : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    funext j
    cases j <;> rfl
  rw [direct,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add,e,sumElim_dotProduct_sumElim]
  exact add_nonneg (hp.dotProduct_mulVec_nonneg _) (hr.dotProduct_mulVec_nonneg _)

theorem direct_trace (P : Sq ι) (R : Sq κ) : (direct P R).trace = P.trace+R.trace := by
  unfold Matrix.trace
  rw [Fintype.sum_sum_type]
  rfl

theorem direct_mul (P Q : Sq ι) (R S : Sq κ) :
    direct P R * direct Q S = direct (P*Q) (R*S) := by
  simp [direct,fromBlocks_multiply]

omit [Fintype ι] [Fintype κ] in
theorem direct_add (P Q : Sq ι) (R S : Sq κ) :
    direct P R + direct Q S = direct (P+Q) (R+S) := by
  simp [direct,fromBlocks_add]

end

omit [Fintype ι] [Fintype κ] in
theorem direct_one : direct (1 : Sq ι) (1 : Sq κ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [direct,Matrix.one_apply]

theorem direct_pow (P : Sq ι) (R : Sq κ) (m : ℕ) :
    (direct P R)^m = direct (P^m) (R^m) := by
  induction m with
  | zero => simp [direct_one]
  | succ m ih => rw [pow_succ,ih,direct_mul,pow_succ,pow_succ]

theorem direct_root (hp : P.PosSemidef) (hr : R.PosSemidef) (hm : 0 < m) :
    root m (direct P R) = direct (root m P) (root m R) := by
  have g := power_root (direct_pos (root_positive hp m) (root_positive hr m)) hm
  rw [direct_pow,root_power hp hm,root_power hr hm] at g
  exact g

theorem scale_root (hp : P.PosSemidef) (a : 0 ≤ r) (hm : 0 < m) :
    root m (r • P) = (r^(1/(m:ℝ))) • root m P := by
  have e : (r^(1/(m:ℝ)))^m = r := by
    rw [← Real.rpow_mul_natCast a,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),Real.rpow_one]
  have g := power_root ((root_positive hp m).smul (Real.rpow_nonneg a (1/(m:ℝ)))) hm
  rw [smul_pow,e,root_power hp hm] at g
  exact g

end FormalResearch.Quantum.Renyi.Petz
