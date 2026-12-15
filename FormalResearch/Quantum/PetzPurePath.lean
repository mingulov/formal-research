import FormalResearch.Quantum.PetzPurePair
import FormalResearch.Quantum.PetzPath
import FormalResearch.Quantum.PetzZ

/-!
# The complementary pure-state path

Move the first crossover from one half down to the desired value.
This starts with orthogonal branches and ends at the pure model.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem phase_involution (r : ℝ) : Swaps (phase₀ r) (phase₁ r) := by
  rw [phase₀,phase₁,ray,ray,ket,mirror,mat_outer,mat_outer]
  exact phase_swap _ _

theorem phase_start : ErasureExperiment (phase₀ (1/2)) (phase₁ (1/2)) := by
  apply reveal_erased (phase_bit (by norm_num) le_rfl).1
  have g := (phase_overlap (by norm_num) le_rfl).cross
  rw [show (1:ℝ)-2*(1/2) = 0 by norm_num,Complex.ofReal_zero] at g
  rw [phase₀,phase₁,half,half,Matrix.smul_mul,Matrix.mul_smul,ray,ray,
    vecMulVec_mul_vecMulVec]
  rw [g,zero_smul,vecMulVec_zero,smul_zero,smul_zero]

theorem phase_last : ErasureExperiment (phase₀ 0) (phase₁ 0) := by
  apply full_erased (phase_bit le_rfl (by norm_num)).1
  simp [phase₀,phase₁,ket,mirror]

theorem phase_path (hm : 1 < m) (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2) :
    Path m (fun x => phase₀ (1/2-x)) (fun x => phase₁ (1/2-x))
      (phase₀ s) (phase₁ s) (1/2-r) := by
  have n : 0 < m := by omega
  have g (x) (hx : x ∈ Set.Icc 0 (1/2-r)) : 1/2-x ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  refine ⟨sub_nonneg.mpr b,fun x hx => phase_bit (g x hx).1 (g x hx).2,
    fun x _ => phase_involution _,by simpa using phase_start,?_,?_,?_,?_⟩
  · have f : Continuous (fun x => 2^m/2*z m (1/2-x)) := by unfold z; fun_prop
    refine f.continuousOn.congr ?_
    intro x hx
    exact phase_cost (g x hx).1 (g x hx).2 n
  · have f : Continuous (fun x => 2^m/2*z m (conv (1/2-x) s)) := by unfold z conv; fun_prop
    refine f.continuousOn.congr ?_
    intro x hx
    exact phase_joint (g x hx).1 (g x hx).2 c d n
  · intro x hx
    rw [sub_sub_cancel,phase_cost a b n,phase_cost (g x hx).1 (g x hx).2 n]
    exact mul_le_mul_of_nonneg_left ((z_decreasing hm).antitoneOn ⟨a,b⟩
      (g x hx) (by linarith [hx.2])) (by positivity)
  · rw [sub_sub_cancel]
    rcases a.eq_or_lt with h|h
    · right
      subst r
      exact phase_last
    · left
      have q := z_decreasing hm ⟨le_rfl,by norm_num⟩ ⟨a,b⟩ h
      rw [show z m 0 = 1 by simp [z,n.ne']] at q
      rw [phase_cost a b n]
      exact mul_lt_of_lt_one_right (by positivity) q

end FormalResearch.Quantum.Renyi.Petz
