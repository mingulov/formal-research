import FormalResearch.Discrete.FanFiniteCover

/-!
# An alphabet-limited test at prescribed density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def FiniteAt (A : Pattern 2 I E) (M : ℕ) (P C : ℝ) :=
  ∀ {V : Type} [Fintype V], Fintype.card V ≤ M →
    ∀ (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop), Paths.density p R = P → Atomic A p R C

def FiniteAll (A : Pattern 2 I E) (M : ℕ) (C : ℝ) :=
  ∀ {P : ℝ}, 0 < P → FiniteAt A M P C

variable {m : ℕ} [NeZero m]

theorem finite_test (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P)
    (u : FiniteAt A (3*m) P C) (f : FiniteTable m)
    (l : L ≤ 1) (v : h ≤ 1) (o : 1 ≤ L+h) (n : 0 ≤ β) (b : β ≤ 1)
    (e : (1-β)*L+β*(h*finiteMean m f) = P) :
    1 ≤ C * ((L/P)^W.card + (L+h-1)/P +
      h^U.card * finiteChance f (overlapLater β n b) U J / P^(U.card*J.card+U.card)) := by
  let q := overlapEarlier L h l v o
  let w := overlapLater β n b
  have a : q.mass (fun r => r ≠ 2) = L := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  have t : q.mass (fun r => r ≠ 1) = h := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (2:Fin 3) ≠ 1 by decide]
  have y : Paths.density (sides (finiteSplit m q) (finiteSplit m w)) (finiteRel f) = P := by
    rw [finite_degree,a,t]
    exact e
  have N : Fintype.card (FiniteLetter m) ≤ 3*m := by simp [FiniteLetter]
  have k := finite_cover r ne hj hi hw hp y (u N _ _ y)
  rw [a,t] at k
  exact k

end FormalResearch.Discrete.Paths.Fan
