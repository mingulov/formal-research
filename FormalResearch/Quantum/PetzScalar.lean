import FormalResearch.Quantum.PetzSymPath
import FormalResearch.Quantum.PetzPurePath

/-!
# Two complementary scalar endpoints

The powered crossover pair gives H+G minus the convolution entropy.
The pure pair gives log 2 minus the complementary convolution entropy.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem symmetric_output (hm : 0 < m) (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2) :
    up m (cnot (sym₀ m r) (sym₁ m r) (sym₀ m s) (sym₁ m s)) =
      ordinary m r + ordinary m s - ordinary m (conv r s) := by
  obtain ⟨e,f⟩ := conv_range a b c d
  have x := z_pos a b m
  have y := z_pos c d m
  rw [up,symmetric_joint a b c d hm,Real.log_div (z_pos e f m).ne' (by positivity),
    Real.log_mul x.ne' y.ne',ordinary,ordinary,ordinary,← neg_sub (m:ℝ) 1]
  simp only [div_neg_eq_neg_div]
  ring

theorem phase_output (hm : 1 < m) (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2) :
    up m (cnot (phase₀ r) (phase₁ r) (phase₀ s) (phase₁ s)) =
      log 2 - ordinary m (conv r s) := by
  obtain ⟨e,f⟩ := conv_range a b c d
  have n : 0 < m := by omega
  rw [← phase_entropy e f hm,up,phase_joint a b c d n,up,phase_cost e f n]

end FormalResearch.Quantum.Renyi.Petz
