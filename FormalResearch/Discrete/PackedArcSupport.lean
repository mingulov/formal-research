import FormalResearch.Discrete.PackedArcCarry

/-!
# Clearing whole Frobenius orbits
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

def ArcClosed {K : Type} [Zero K] (c : ℕ → K) :=
  ∀ i ∈ Icc 1 728, c (arcCube i)=0 ↔ c i=0

def ArcCleared {K : Type} [Zero K] (c : ℕ → K) (S : ℕ) :=
  ∀ i, S.testBit i=true → c i=0

variable {K : Type} [Field K] {c : ℕ → K} {m n S : ℕ}

theorem arc_orbit (cl : ArcClosed c) (p : m∈Icc 1 728)
    (t : (arcOrbit m).testBit n=true) : c n=0 ↔ c m=0 := by
  have e := cl m p
  have a := (cl _ (arc_cube m)).trans e
  have b := (cl _ (arc_cube (arcCube m))).trans a
  have d := (cl _ (arc_cube (arcCube (arcCube m)))).trans b
  have r := (cl _ (arc_cube (arcCube (arcCube (arcCube m))))).trans d
  simp only [arcOrbit,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with ((((rfl|rfl)|rfl)|rfl)|rfl)|rfl
  · rfl
  · exact e
  · exact a
  · exact b
  · exact d
  exact r

theorem arc_add (cl : ArcClosed c) (p : m∈Icc 1 728) (a : c m=0)
    (b : ArcCleared c S) : ArcCleared c (S ||| arcOrbit m) := by
  intro i u
  rw [Nat.testBit_or,Bool.or_eq_true] at u
  rcases u with h|h
  · exact b i h
  exact (arc_orbit cl p h).mpr a

theorem arc_empty (c : ℕ → K) : ArcCleared c 0 :=
  fun _ h => by simp at h

theorem arc_guard (p : ArcCleared c S) (i j h d : ℕ) :
    c i*c j*(arcGuard S i j h d : K) = c i*c j*(arcCoeff i j h d : K) := by
  unfold arcGuard
  split
  · next y =>
    rw [Bool.or_eq_true] at y
    rcases y with y|y
    · rw [p i y,zero_mul,zero_mul,zero_mul]
    rw [p j y,mul_zero,zero_mul,zero_mul]
  rfl

end FormalResearch.Discrete.Tight.Packed
