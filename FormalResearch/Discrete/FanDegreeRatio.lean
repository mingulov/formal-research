import FormalResearch.Discrete.FanDegreeStable

/-!
# Differences of forest profiles

Common degree counts cancel from log-price ratios. The
remaining change is exactly a signed score difference.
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


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}


def relativePrice (D : Pattern 2 I E) (D' : Pattern 2 I' E')
    (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  pointPrice D p R / pointPrice D' p R

def degreeDelta (D : Pattern 2 I E) (D' : Pattern 2 I' E') (j : ℕ) :=
  (degreeCount D j:ℝ) - degreeCount D' j

def mobileDelta (D : Pattern 2 I E) (D' : Pattern 2 I' E') (m : ℕ) (P : ℝ)
    (j : Mobile m P) := degreeDelta D D' j.val

def degreeDistance (D : Pattern 2 I E) (D' : Pattern 2 I' E') (m : ℕ) (P : ℝ) :=
  scoreSize (mobileDelta D D' m P)

theorem relative_exp (g : DisjointStars D) (g' : DisjointStars D')
    (b : largestBranch D ≤ m) (b' : largestBranch D' ≤ m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    relativePrice D D' p R =
      exp (∑ j ∈ range (m+1), degreeDelta D D' j * degreeTax p R j) := by
  rw [relativePrice,forest_price g b hp pl e,forest_price g' b' hp pl e,← exp_sub]
  simp only [degreeDelta,sub_mul,sum_sub_distrib]

theorem relative_move (g : DisjointStars D) (g' : DisjointStars D')
    (b : largestBranch D ≤ m) (b' : largestBranch D' ≤ m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) (e' : Paths.density p R' = P)
    (h : rowMass p R = rowMass p R') :
    log (relativePrice D D' p R) - log (relativePrice D D' p R') =
      logScore (mobileDelta D D' m P) p R - logScore (mobileDelta D D' m P) p R' := by
  rw [relative_exp g g' b b' hp pl e,relative_exp g g' b b' hp pl e',log_exp,log_exp]
  unfold mobileDelta
  simpa only [mul_sub,sum_sub_distrib] using
    mobile_change m hp pl e e' h (degreeDelta D D')

theorem relative_switch_upper [Nonempty V] (g : DisjointStars D) (g' : DisjointStars D')
    (b : largestBranch D ≤ m) (b' : largestBranch D' ≤ m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density (uniformPair V) R = P)
    (s : SwitchBudget k R R') :
    let p := uniformPair V
    |log (relativePrice D D' p R) - log (relativePrice D D' p R')| ≤
      2 * scoreRate m P * degreeDistance D D' m P * k / (Fintype.card V:ℝ)^2 := by
  intro p
  rw [relative_move g g' b b' hp pl e (s.margins.2.2.symm.trans e) s.margins.1]
  exact score_switch_upper _ hp pl e s
end FormalResearch.Discrete.Paths.Fan
