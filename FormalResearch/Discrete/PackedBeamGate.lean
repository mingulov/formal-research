import FormalResearch.Discrete.PackedBeamBound

/-!
# Finite check for the positive mixed moments
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

/-- Nonzero power sums on a centered seed can occur only at 5m+6n
with m positive. Equivalently the exponent a satisfies a≥5+6(a mod 5). -/
def beamHole (a : ℕ) := decide (a<5+6*(a%5))

def beamBin (a b i j : ℕ) :=
  decide (3∣pivotBinom a i) || decide (3∣pivotBinom b j) ||
    beamHole (i+j) || beamHole (a-i+(b-j))

def beamGate (a b : ℕ) :=
  pivotTest (fun i => pivotTest (fun j => beamBin a b (i-1) (j-1)) (b+1)) (a+1)

def beamScan (a j : ℕ) :=
  let k := beamStart a+j
  if k<9 then decide (a=0 ∨ (a=2 ∧ k=8)) else
    (decide (k≠9 ∨ a≤2) && beamGate a (k-9))

theorem beam_check :
    pivotTest (fun i =>
      pivotTest (fun j => beamScan (i-1) (j-1)) (29/i)) 29=true := by decide

theorem beam_subtest {a j : ℕ} (p : a<29) (q : j<29/(a+1)) :
    beamScan a j=true := by
  have y := pivot_test beam_check (a+1) (mem_Icc.mpr (by omega))
  exact pivot_test y (j+1) (mem_Icc.mpr (by omega))

theorem beam_guard {a b i j : ℕ} (h : beamGate a b=true) (p : i≤a) (q : j≤b) :
    3∣a.choose i ∨ 3∣b.choose j ∨ i+j<5+6*((i+j)%5) ∨
      a-i+(b-j)<5+6*((a-i+(b-j))%5) := by
  have y := pivot_test h (i+1) (mem_Icc.mpr (by omega))
  have z := pivot_test y (j+1) (mem_Icc.mpr (by omega))
  simp only [beamBin,beamHole,pivot_binom,Bool.or_eq_true,decide_eq_true_eq,
    Nat.add_sub_cancel,or_assoc] at z
  exact z

end FormalResearch.Discrete.Tight.Packed
