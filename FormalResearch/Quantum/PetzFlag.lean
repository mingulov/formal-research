import FormalResearch.Quantum.PetzDirect

/-!
# Affine Petz cost under independent flags

A private classical flag records which of two experiments was used.
The cost before the logarithm is affine in the mixing probability.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def flag (r : ℝ) (P : Sq ι) (R : Sq κ) := direct (r • P) ((1-r) • R)

section
omit [DecidableEq ι] [DecidableEq κ]

theorem flag_pos (a : 0 ≤ r) (b : r ≤ 1) (hp : P.PosSemidef) (hr : R.PosSemidef) :
    (flag r P R).PosSemidef := direct_pos (hp.smul a) (hr.smul (sub_nonneg.mpr b))

theorem flag_trace (hp : P.trace = 1/2) (hr : R.trace = 1/2) (r : ℝ) :
    (flag r P R).trace = 1/2 := by
  rw [flag,direct_trace,trace_smul,trace_smul,hp,hr,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

theorem flag_fair (a : 0 ≤ r) (b : r ≤ 1) (h : FairBit P Q) (g : FairBit R S) :
    FairBit (flag r P R) (flag r Q S) := by
  have p := flag_trace h.2.1 g.2.1 r
  have q := flag_trace h.2.2 g.2.2 r
  exact ⟨⟨flag_pos a b h.1.left g.1.left,flag_pos a b h.1.right g.1.right,
    by rw [trace_add,p,q]; norm_num⟩,p,q⟩

end

theorem flag_root (a : 0 ≤ r) (b : r ≤ 1) (hp : P.PosSemidef) (hr : R.PosSemidef)
    (hm : 0 < m) :
    root m (flag r P R) = direct ((r^(1/(m:ℝ))) • root m P) (((1-r)^(1/(m:ℝ))) • root m R) := by
  have c := sub_nonneg.mpr b
  rw [flag,direct_root (hp.smul a) (hr.smul c) hm,scale_root hp a hm,scale_root hr c hm]

theorem scalar_root (a : 0 ≤ r) (hm : 0 < m) : (r^(1/(m:ℝ)))^m = r := by
  rw [← Real.rpow_mul_natCast a,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),Real.rpow_one]

theorem flag_cost (a : 0 ≤ r) (b : r ≤ 1) (h : State P Q) (g : State R S) (hm : 0 < m) :
    upK m (cq (flag r P R) (flag r Q S)) = r*upK m (cq P Q) + (1-r)*upK m (cq R S) := by
  rw [cost_eq m (flag_pos a b h.left g.left) (flag_pos a b h.right g.right),
    cost_eq m h.left h.right,cost_eq m g.left g.right,cost,cost,cost,
    flag_root a b h.left g.left hm,flag_root a b h.right g.right hm,
    direct_add,← smul_add,← smul_add,direct_pow,smul_pow,smul_pow,
    scalar_root a hm,scalar_root (sub_nonneg.mpr b) hm,direct_trace,
    trace_smul,trace_smul,Complex.add_re,Complex.smul_re,Complex.smul_re]
  rfl

theorem flag_swap (r : ℝ) (h : Swaps P Q) (g : Swaps R S) :
    Swaps (flag r P R) (flag r Q S) := by
  obtain ⟨X,p,q⟩ := h
  obtain ⟨Y,u,v⟩ := g
  refine ⟨direct X Y,by rw [direct_mul,p,u,direct_one],?_⟩
  rw [flag,flag,direct_mul,direct_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,q,v]

end FormalResearch.Quantum.Renyi.Petz
