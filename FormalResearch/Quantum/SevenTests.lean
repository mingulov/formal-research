import FormalResearch.Quantum.SevenEngine

/-!
# Kernel-checked signs of the 62 residuals

Decide reduces only Lean integers and the sound test from SevenSign.
No generated polynomial coefficients need to be trusted.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


set_option maxHeartbeats 42000000 in
theorem change_row_test (j : ℕ) (g : j ≤ 6) : strong (change (rod 2) (rod j)) lowScale true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 42000000 in
theorem change_column_test (i : ℕ) (g : i ≤ 6) : strong (change (rod i) (rod 2)) lowScale true := by
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 180000000 in
theorem loss_test (i j : ℕ) (g : i ≤ 6) (h : j ≤ 6) : strong (lossInk (rod i) (rod j)) highScale false := by
  interval_cases i <;> interval_cases j <;> decide +kernel


end FormalResearch.Quantum.Renyi.Lower.Seven
