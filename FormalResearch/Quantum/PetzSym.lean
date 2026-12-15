import FormalResearch.Quantum.PetzObstruction
import FormalResearch.Quantum.PetzSwap

/-!
# Symmetric bit models at every integer denominator

A binary symmetric channel with powered crossover realizes any
prescribed Petz entropy. This gives a two-dimensional partner for
an optimal qutrit in the erasure lower bound.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

def z (m : ℕ) (r : ℝ) := r^m+(1-r)^m

def ordinary (m : ℕ) (r : ℝ) := log (z m r)/(1-(m:ℝ))

variable {m : ℕ} {r H G : ℝ}

theorem z_pos (a : 0 ≤ r) (b : r ≤ 1/2) (m : ℕ) : 0 < z m r := by
  have t : 0 < 1-r := by linarith
  unfold z
  positivity

theorem z_cont (m : ℕ) : Continuous (z m) := by unfold z; fun_prop

theorem ordinary_cont (m : ℕ) : ContinuousOn (ordinary m) (Set.Icc 0 (1/2)) := by
  exact ((z_cont m).continuousOn.log (fun x hx => (z_pos hx.1 hx.2 m).ne')).div_const _

theorem ordinary_left (hm : 0 < m) : ordinary m 0 = 0 := by
  simp [ordinary,z,hm.ne']

theorem ordinary_right (hm : 1 < m) : ordinary m (1/2) = log 2 := by
  have n : (1:ℝ) < m := by exact_mod_cast hm
  have e : z m (1/2) = 2/2^m := by
    rw [z,show (1:ℝ)-1/2 = 1/2 by norm_num,div_pow,one_pow]
    ring
  rw [ordinary,e,Real.log_div (by norm_num) (by positivity),Real.log_pow,
    div_eq_iff (by linarith : 1-(m:ℝ) ≠ 0)]
  ring

theorem crossover (hm : 1 < m) (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1/2 ∧ ordinary m r = H := by
  have e : H ∈ Set.Icc (ordinary m 0) (ordinary m (1/2)) := by
    rw [ordinary_left (by omega : 0 < m),ordinary_right hm]
    exact ⟨a,b⟩
  obtain ⟨r,⟨l,u⟩,h⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) (ordinary_cont m) e
  exact ⟨r,l,u,h⟩

def sym₀ (m : ℕ) (r : ℝ) := (1/(2*z m r)) • (bsc₀ r)^m
def sym₁ (m : ℕ) (r : ℝ) := (1/(2*z m r)) • (bsc₁ r)^m

theorem diag_pow (a b : ℝ) (m : ℕ) :
    (mat a 0 0 b)^m = mat (a^m) 0 0 (b^m) := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  | succ m ih => rw [pow_succ,ih,mat_mul,pow_succ,pow_succ]; simp

theorem sym_fair (a : 0 ≤ r) (b : r ≤ 1/2) (m : ℕ) : FairBit (sym₀ m r) (sym₁ m r) := by
  have h := bsc_fair a b
  have t := z_pos a b m
  have e : (1/(2*z m r)) * z m r = 1/2 := by field_simp
  have p : (sym₀ m r).trace = 1/2 := by
    rw [sym₀,bsc₀,diag_pow,mat_smul,mat_trace,← mul_add,add_comm ((1-r)^m),
      show r^m+(1-r)^m = z m r from rfl,e]
    norm_num
  have q : (sym₁ m r).trace = 1/2 := by
    rw [sym₁,bsc₁,diag_pow,mat_smul,mat_trace,← mul_add,
      show r^m+(1-r)^m = z m r from rfl,e]
    norm_num
  exact ⟨⟨(h.left.pow _).smul (by positivity),(h.right.pow _).smul (by positivity),
    by rw [trace_add,p,q]; norm_num⟩,p,q⟩

theorem sym_root (a : 0 ≤ r) (b : r ≤ 1/2) (hm : 0 < m) :
    root m (sym₀ m r) = weight m (2*z m r) • bsc₀ r ∧
    root m (sym₁ m r) = weight m (2*z m r) • bsc₁ r := by
  have h := bsc_fair a b
  have t : 0 < 2*z m r := mul_pos (by norm_num) (z_pos a b m)
  have p := power_root (h.left.smul (weight_pos t m).le) hm
  have q := power_root (h.right.smul (weight_pos t m).le) hm
  rw [smul_pow,weight_power t hm] at p q
  exact ⟨p,q⟩

theorem symmetric_cost (a : 0 ≤ r) (b : r ≤ 1/2) (hm : 0 < m) :
    upK m (cq (sym₀ m r) (sym₁ m r)) = 1/z m r := by
  have t := z_pos a b m
  have h := (sym_fair a b m).1
  obtain ⟨p,q⟩ := sym_root a b hm
  have e : bsc₀ r + bsc₁ r = 1 := by
    rw [bsc₀,bsc₁,mat_add,sub_add_cancel,add_sub_cancel,zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  rw [cost_eq m h.left h.right,cost,p,q,← smul_add,e,smul_pow,one_pow,weight_power (by positivity) hm,
    trace_smul,trace_one,Complex.smul_re,smul_eq_mul]
  norm_num
  ring

theorem symmetric_entropy (a : 0 ≤ r) (b : r ≤ 1/2) (hm : 0 < m) :
    up m (cq (sym₀ m r) (sym₁ m r)) = ordinary m r := by
  rw [up,symmetric_cost a b hm,ordinary,one_div,Real.log_inv,← neg_sub (m:ℝ) 1,
    div_neg_eq_neg_div,neg_div]


end FormalResearch.Quantum.Renyi.Petz
