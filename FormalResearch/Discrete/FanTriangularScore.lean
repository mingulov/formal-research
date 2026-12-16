import FormalResearch.Discrete.FanTriangularTest

/-!
# Signed log scores on the active degrees

Restrict to the degrees for which row and column sums are
insufficient. Coefficients need not be integral or positive.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


def mobileSet (m : ℕ) (P : ℝ) :=
  (range (m+1)).filter (fun j => 2 ≤ j ∧ ¬ FullMixed j P)

abbrev Mobile (m : ℕ) (P : ℝ) := ↥(mobileSet m P)

theorem mobile_spec (i : Mobile m P) :
    i.val ≤ m ∧ 2 ≤ i.val ∧ ¬ FullMixed i.val P := by
  obtain ⟨k,b⟩ := mem_filter.mp i.property
  exact ⟨Nat.le_of_lt_succ (mem_range.mp k),b⟩

def scoreSize (v : X → ℝ) := ∑ i, |v i|

def logScore (v : Mobile m P → ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  ∑ i, v i * logTariff i.val p R

def testScore (v : Mobile m P → ℝ) (w : ProbeLaw) := ∑ i, v i * probeGap w i.val

theorem testScore_eq (v : Mobile m P → ℝ) (w : ProbeLaw) :
    testScore v w = logScore v w blockProbe - logScore v w spreadProbe := by
  simp only [testScore,probeGap,mul_sub,sum_sub_distrib,logScore]

theorem scoreSize_nn (v : X → ℝ) : 0 ≤ scoreSize v := sum_nonneg fun _ _ => abs_nonneg _

theorem scoreSize_single (v : X → ℝ) (i : X) : |v i| ≤ scoreSize v :=
  single_le_sum (f:=fun i => |v i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem scoreSize_nonempty {v : X → ℝ} (h : 0 < scoreSize v) :
    (univ.filter (fun i => v i ≠ 0)).Nonempty := by
  by_contra x
  refine h.ne' (sum_eq_zero ?_)
  intro i _
  exact abs_eq_zero.mpr (by_contra (fun y => x ⟨i,mem_filter.mpr ⟨mem_univ _,y⟩⟩))
end FormalResearch.Discrete.Paths.Fan
