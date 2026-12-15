import FormalResearch.Quantum.Variational

/-!
# The one-sided variational restriction

Use Wᵢ = vᵢ vᵢ* with vᵢ the columns of the whitening congruence;
these are *not* orthogonal projectors in the original coordinates.
Both A and B have vanishing off-diagonal compressions in that frame.
The left and right terms require distinct contractions.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

structure Frame (A B : Sq κ) where
  W : κ → Sq κ
  b : κ → ℝ
  self : ∀ i, (W i)ᴴ = W i
  aij : ∀ i j, W i * A * W j = if i = j then W i else 0
  bij : ∀ i j, W i * B * W j = if i = j then b i • W i else 0
  total : ∑ i, W i = A⁻¹

variable {A B : Sq κ} {M D : Sq ι} {u : ℝ}

def joint (M D : Sq ι) (A B : Sq κ) := M ⊗ₖ A + D ⊗ₖ B

def Frame.weight (f : Frame A B) (i : κ) := (f.W i).trace.re

def Frame.trial (f : Frame A B) (Y : κ → Sq ι) := ∑ i, Y i ⊗ₖ f.W i

theorem Frame.weight_trace (f : Frame A B) (i : κ) : (f.W i).trace = (f.weight i:ℂ) := by
  have h := trace_conjTranspose (f.W i)
  rw [f.self] at h
  have him := congrArg Complex.im h
  simp at him
  apply Complex.ext
  · rfl
  · simp
    linarith

omit [DecidableEq ι] in
theorem Frame.trace_tensor (f : Frame A B) (i : κ) (X : Sq ι) :
    (X ⊗ₖ f.W i).trace.re = f.weight i * X.trace.re := by
  rw [trace_kronecker,f.weight_trace]
  simp [mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem Frame.star_trial (f : Frame A B) (Y : κ → Sq ι) :
    (f.trial Y)ᴴ = f.trial (fun i => (Y i)ᴴ) := by
  simp only [trial,conjTranspose_sum,conjTranspose_kronecker,f.self]

omit [DecidableEq ι] in
theorem Frame.piece (f : Frame A B) (M D X Y : Sq ι) (i j : κ) :
    (X ⊗ₖ f.W i) * joint M D A B * (Y ⊗ₖ f.W j) =
      if i = j then (X*(M+f.b i • D)*Y) ⊗ₖ f.W i else 0 := by
  unfold joint
  rw [Matrix.mul_add,Matrix.add_mul]
  simp only [← mul_kronecker_mul,f.aij,f.bij]
  by_cases h : i = j
  · rw [if_pos h,if_pos h,if_pos h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,add_kronecker,smul_kronecker,kronecker_smul]
  · simp [h]

omit [DecidableEq ι] in
theorem Frame.contract (f : Frame A B) (M D : Sq ι) (X Y : κ → Sq ι) :
    f.trial X * joint M D A B * f.trial Y =
      f.trial (fun i => X i * (M+f.b i • D) * Y i) := by
  unfold trial
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  simp only [f.piece,Finset.sum_ite_eq,Finset.mem_univ,if_true]

omit [DecidableEq ι] in
theorem Frame.trace_trial (f : Frame A B) (X : κ → Sq ι) :
    (f.trial X).trace.re = ∑ i, f.weight i * (X i).trace.re := by
  simp only [trial,trace_sum,Complex.re_sum,f.trace_tensor]

omit [DecidableEq ι] in
theorem Frame.linear (f : Frame A B) (M : Sq ι) (Y : κ → Sq ι) :
    ((f.trial Y)ᴴ * (M ⊗ₖ (1 : Sq κ))).trace.re =
      ∑ i, f.weight i * ((Y i)ᴴ * M).trace.re := by
  rw [f.star_trial]
  unfold trial
  rw [Finset.sum_mul,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_kronecker_mul,Matrix.mul_one,f.trace_tensor]

omit [DecidableEq ι] in
theorem Frame.left_penalty (f : Frame A B) (M D : Sq ι) (Y : κ → Sq ι) :
    ((f.trial Y)ᴴ * joint M D A B * f.trial Y).trace.re =
      ∑ i, f.weight i * ((Y i)ᴴ * (M+f.b i • D) * Y i).trace.re := by
  rw [f.star_trial,f.contract,f.trace_trial]

omit [DecidableEq ι] in
theorem Frame.right_penalty (f : Frame A B) (M D : Sq ι) (Y : κ → Sq ι) :
    ((f.trial Y)ᴴ * f.trial Y * joint M D A B).trace.re =
      ∑ i, f.weight i * ((Y i)ᴴ * Y i * (M+f.b i • D)).trace.re := by
  rw [Matrix.mul_assoc,trace_mul_comm,f.star_trial,f.contract,
    f.trace_trial]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_mul_cycle (Y i) _ ((Y i)ᴴ)]

omit [DecidableEq ι] in
theorem Frame.score_trial (f : Frame A B) (u : ℝ) (M D : Sq ι) (Y : κ → Sq ι) :
    score u (joint M D A B) (M ⊗ₖ (1 : Sq κ)) (f.trial Y) =
      ∑ i, f.weight i * score u (M+f.b i • D) M (Y i) := by
  unfold score
  rw [f.linear,f.left_penalty,f.right_penalty,Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Pointwise in the interpolation parameter, including both endpoints. -/
theorem Frame.comparison (f : Frame A B) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hj : (joint M D A B).PosDef) (hi : ∀ i, (M+f.b i • D).PosDef) :
    (∑ i, f.weight i * metricAt u (M+f.b i • D) M) ≤
      metricAt u (joint M D A B) (M ⊗ₖ (1 : Sq κ)) := by
  choose Y hy using fun i => score_attained hu (hi i) M
  have le := trial_lower hu hj (M ⊗ₖ (1 : Sq κ)) (f.trial Y)
  rw [f.score_trial] at le
  simpa only [hy] using le


end FormalResearch.Quantum.Erasure
