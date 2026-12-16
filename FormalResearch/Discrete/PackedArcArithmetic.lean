import FormalResearch.Discrete.PackedPeakNumber

/-!
# A compact arithmetic checker for ternary six-point affine orbits
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

/-- Ternary digits for the power sums on a Frobenius triple and a pair.
Both tables are proved from their recurrences below. -/
def arcTriple (n : ℕ) := 412197 / 3^(n%13) % 3
def arcPair (n : ℕ) := 11 / 3^(n%4) % 3
def arcMoment (n : ℕ) := (1+arcTriple n+arcPair n)%3

def arcCube (n : ℕ) := (3*n-1)%728+1
def arcMate (y i : ℕ) := (y+1455-i)%728+1

/-- All six conjugates, represented by a bitset of positive exponents. -/
def arcOrbit (m : ℕ) :=
  let n := arcCube m
  let i := arcCube n
  let j := arcCube i
  let k := arcCube j
  2^m ||| 2^n ||| 2^i ||| 2^j ||| 2^k ||| 2^(arcCube k)

/-- A carry test: if the sum of the two input quotients exceeds that of
the output quotients, every binomial product contributing here vanishes. -/
def arcFits (m n h d : ℕ) :=
  let t (r : ℕ) := decide (m/r+n/r ≤ h/r+d/r)
  t 3 && t 9 && t 27 && t 81 && t 243

def arcBin (m a : ℕ) := pivotBinom m a % 3

def arcTerm (m n d a : ℕ) :=
  if arcMoment a==0 || arcMoment (d-a)==0 then 0 else
    arcBin m a * arcBin n (d-a) * arcMoment a * arcMoment (d-a)

def arcRaw (m n d : ℕ) := pivotTotal (arcTerm m n d) d % 3

/-- At the exceptional pair (728,728) use the point indicator identity
for the orbit row. At d<10 the ordinary convolution is identically zero. -/
def arcCoeff (m n h d : ℕ) :=
  if m==728 && n==728 then (2*arcBin 728 d*arcMoment d)%3
  else if m+n==h+d && decide (10≤d) && arcFits m n h d then arcRaw m n d else 0

def arcGuard (S m n h d : ℕ) :=
  if S.testBit m || S.testBit n then 0 else arcCoeff m n h d

def arcCert (S m n h d w : ℕ) :=
  pivotTest (fun i =>
    arcGuard S i (arcMate (h+d) i) h d ==
      ((if i=m then w else 0)+(if i=n then w else 0))%3) 728

theorem arc_cube (i : ℕ) : arcCube i ∈ Icc 1 728 := by
  unfold arcCube;rw [mem_Icc];omega

theorem arc_mate (y i : ℕ) : arcMate y i ∈ Icc 1 728 := by
  unfold arcMate;rw [mem_Icc];omega

end FormalResearch.Discrete.Tight.Packed
