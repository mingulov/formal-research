import FormalResearch.Discrete.PackedSixWidth

/-!
# A small arithmetic checker for the order-81 scalar obstruction
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

/-- Positive powers of a nonzero field element are taken in {1,…,80};
we use the representative 80, not 0, for the trivial character. -/
def pivotCube (m : ℕ) := (3*m-1)%80+1
def pivotMate (y i : ℕ) := (y+159-i)%80+1
def pivotDual (d a : ℕ) := (d+31-a)%16+1

def pivotBinom (m a : ℕ) :=
  if a ≤ m then m.factorial / (a.factorial * (m-a).factorial) else 0

def pivotTotal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pivotTotal f n + f (n+1)

/-- Coefficient for the indicated pair in the weighted square identity. -/
def pivotCoeff (m n d : ℕ) :=
  pivotTotal (fun a => pivotBinom m (5*a) * pivotBinom n (5*pivotDual d a)) 16 % 3

def pivotTest (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => pivotTest f n && f (n+1)

theorem pivot_binom (m a : ℕ) : pivotBinom m a=m.choose a := by
  unfold pivotBinom
  split
  · next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem pivot_total (f : ℕ → ℕ) (n : ℕ) : pivotTotal f n=∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp [pivotTotal]
  | succ n ih => rw [pivotTotal,ih,sum_Icc_succ_top (by omega)]

theorem pivot_test {f : ℕ → Bool} {n : ℕ} (p : pivotTest f n=true)
    (a : ℕ) (w : a∈Icc 1 n) : f a=true := by
  induction n with
  | zero => simp at w
  | succ n ih =>
    rw [pivotTest,Bool.and_eq_true] at p
    rw [mem_Icc] at w
    rcases eq_or_ne a (n+1) with rfl|h
    · exact p.2
    exact ih p.1 (mem_Icc.mpr (by omega))

theorem pivot_coefficient {K : Type} [Field K] [CharP K 3] (m n d : ℕ) :
    (pivotCoeff m n d : K) =
      ∑ a ∈ Icc 1 16, (m.choose (5*a) : K) * (n.choose (5*pivotDual d a) : K) := by
  rw [pivotCoeff,← CharP.cast_eq_mod K 3,pivot_total,Nat.cast_sum]
  simp only [Nat.cast_mul,pivot_binom]

theorem pivot_mate (y i : ℕ) : pivotMate y i ∈ Icc 1 80 := by
  unfold pivotMate;rw [mem_Icc];omega

theorem pivot_dual (d a : ℕ) : pivotDual d a ∈ Icc 1 16 := by
  unfold pivotDual;rw [mem_Icc];omega

theorem pivot_cube (i : ℕ) : pivotCube i ∈ Icc 1 80 := by
  unfold pivotCube;rw [mem_Icc];omega

end FormalResearch.Discrete.Tight.Packed
