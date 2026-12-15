import FormalResearch.Quantum.PetzSmall
import FormalResearch.Quantum.LowerSixPure

/-!
# Pure-state Petz models

The qubit pair consists of the two opposite phases of a unit vector.
Its Petz entropy is log 2 minus the ordinary order-m binary entropy.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def ray (v : ι → ℂ) := vecMulVec v (star v)
def ket (r : ℝ) : Fin 2 → ℂ := ![((√(1-r):ℝ):ℂ),((√r:ℝ):ℂ)]
def mirror (r : ℝ) : Fin 2 → ℂ := ![((√(1-r):ℝ):ℂ),((-√r:ℝ):ℂ)]
def phase₀ (r : ℝ) := half (ray (ket r))
def phase₁ (r : ℝ) := half (ray (mirror r))

theorem ray_root (v : ι → ℂ) (e : (ray v).trace = 1) (hm : 0 < m) :
    root m (half (ray v)) = weight m 2 • ray v := by
  have p : Six.PureState (ray v) := ⟨v,rfl⟩
  have h : (ray v).PosSemidef := posSemidef_vecMulVec_self_star _
  have g : (ray v)^m = ray v := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih (by omega),p.idem e]
  have z := power_root (h.smul (weight_pos (show (0:ℝ) < 2 by norm_num) m).le) hm
  rw [smul_pow,weight_power (by norm_num) hm,g] at z
  exact z

theorem phase_fair (a : 0 ≤ r) (b : r ≤ 1/2) : Fair (ray (ket r)) (ray (mirror r)) := by
  refine ⟨posSemidef_vecMulVec_self_star _,posSemidef_vecMulVec_self_star _,?_,?_⟩
  · rw [ket,ray,mat_outer,mat_trace,Real.sq_sqrt a,Real.sq_sqrt (by linarith),
      sub_add_cancel,Complex.ofReal_one]
  · rw [mirror,ray,mat_outer,mat_trace,neg_sq,Real.sq_sqrt a,Real.sq_sqrt (by linarith),
      sub_add_cancel,Complex.ofReal_one]

theorem phase_bit (a : 0 ≤ r) (b : r ≤ 1/2) : FairBit (phase₀ r) (phase₁ r) := by
  have h := phase_fair a b
  exact ⟨⟨h.hp,h.hq,h.tr⟩,by simp [phase₀,half,h.lt,Complex.real_smul],
    by simp [phase₁,half,h.rt,Complex.real_smul]⟩

theorem phase_sum (a : 0 ≤ r) (b : r ≤ 1/2) :
    ray (ket r) + ray (mirror r) = mat (2*(1-r)) 0 0 (2*r) := by
  rw [ket,mirror,ray,ray,mat_outer,mat_outer,mat_add,neg_sq,Real.sq_sqrt a,Real.sq_sqrt (by linarith)]
  congr 1 <;> ring

theorem phase_cost (a : 0 ≤ r) (b : r ≤ 1/2) (hm : 0 < m) :
    upK m (cq (phase₀ r) (phase₁ r)) = 2^m/2*z m r := by
  have h := phase_fair a b
  rw [phase₀,phase₁,cost_eq m h.hp h.hq,cost,ray_root _ h.lt hm,ray_root _ h.rt hm,
    ← smul_add,phase_sum a b,smul_pow,weight_power (by norm_num) hm,
    trace_smul,Complex.smul_re,smul_eq_mul,diag_pow,mat_trace,Complex.ofReal_re,
    mul_pow,mul_pow,z]
  ring

theorem phase_entropy (a : 0 ≤ r) (b : r ≤ 1/2) (hm : 1 < m) :
    up m (cq (phase₀ r) (phase₁ r)) = log 2 - ordinary m r := by
  have n : (1:ℝ) < m := by exact_mod_cast hm
  rw [up,phase_cost a b (by omega),Real.log_mul (by positivity) (z_pos a b m).ne',
    Real.log_div (by positivity) (by norm_num),Real.log_pow,ordinary,
    ← neg_sub (m:ℝ) 1,div_neg_eq_neg_div,sub_neg_eq_add,div_eq_iff (by linarith : (m:ℝ)-1 ≠ 0)]
  rw [add_mul,div_mul_cancel₀ _ (by linarith : (m:ℝ)-1 ≠ 0)]
  ring

end FormalResearch.Quantum.Renyi.Petz
