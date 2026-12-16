import FormalResearch.Discrete.PackedPivotArithmetic

/-!
# Frobenius orbit support and elimination certificates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

/-- Nonzero coefficients of a ternary-valued polynomial are closed under cubing. -/
def PivotClosed {K : Type} [Zero K] (c : ℕ → K) :=
  ∀ i ∈ Icc 1 80, c (pivotCube i)=0 ↔ c i=0

def pivotOrbit (m i : ℕ) : Bool :=
  i==m || i==pivotCube m || i==pivotCube (pivotCube m) ||
  i==pivotCube (pivotCube (pivotCube m))

def pivotOut (S : List ℕ) (i : ℕ) := S.any fun m => pivotOrbit m i

def PivotCleared {K : Type} [Zero K] (c : ℕ → K) (S : List ℕ) :=
  ∀ i, pivotOut S i=true → c i=0

def pivotGuard (S : List ℕ) (i j d : ℕ) :=
  if pivotOut S i || pivotOut S j then 0 else pivotCoeff i j d

def pivotCert (S : List ℕ) (m n h d w : ℕ) :=
  pivotTest (fun i =>
    pivotGuard S i (pivotMate (h+5*d) i) d ==
      ((if i=m then w else 0)+(if i=n then w else 0))%3) 80

variable {K : Type} [Field K] {c : ℕ → K} {m n : ℕ} {S : List ℕ}

theorem pivot_orbit (cl : PivotClosed c) (p : m∈Icc 1 80)
    (t : pivotOrbit m n=true) : c n=0 ↔ c m=0 := by
  simp only [pivotOrbit,Bool.or_eq_true,beq_iff_eq] at t
  rcases t with ((rfl|rfl)|rfl)|rfl
  · rfl
  · exact cl m p
  · exact (cl _ (pivot_cube _)).trans (cl m p)
  exact (cl _ (pivot_cube _)).trans ((cl _ (pivot_cube _)).trans (cl m p))

theorem pivot_add (cl : PivotClosed c) (p : m∈Icc 1 80) (a : c m=0)
    (b : PivotCleared c S) : PivotCleared c (m::S) := by
  intro i u
  rw [pivotOut,List.any_cons,Bool.or_eq_true] at u
  rcases u with h|h
  · exact (pivot_orbit cl p h).mpr a
  exact b i h

theorem pivot_empty (c : ℕ → K) : PivotCleared c [] :=
  fun _ h => by simp [pivotOut] at h

theorem pivot_guard (p : PivotCleared c S) (i j d : ℕ) :
    c i*c j*(pivotGuard S i j d : K) = c i*c j*(pivotCoeff i j d : K) := by
  unfold pivotGuard
  split
  · next h =>
    rw [Bool.or_eq_true] at h
    rcases h with h|h
    · rw [p i h,zero_mul,zero_mul,zero_mul]
    rw [p j h,mul_zero,zero_mul,zero_mul]
  rfl

end FormalResearch.Discrete.Tight.Packed
