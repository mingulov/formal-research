import FormalResearch.Quantum.SixEngine

/-!
# Kernel-checked signs of the 47 residuals

Decide reduces only Lean integers and the sound test from SixSign.
No generated polynomial coefficients need to be trusted.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


set_option maxHeartbeats 20000000 in
theorem change_row_test (j : ℕ) (g : j ≤ 5) : strong (change (rod 2) (rod j)) lowScale := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 20000000 in
theorem change_column_test (i : ℕ) (g : i ≤ 5) : strong (change (rod i) (rod 2)) lowScale := by
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 90000000 in
theorem loss_test (i j : ℕ) (g : i ≤ 5) (h : j ≤ 5) : strong (lossInk (rod i) (rod j)) highScale := by
  interval_cases i <;> interval_cases j <;> decide +kernel


end FormalResearch.Quantum.Renyi.Lower.Six
