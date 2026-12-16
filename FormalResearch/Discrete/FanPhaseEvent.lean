import FormalResearch.Discrete.FanPhaseTrim

/-!
# Splitting the all-high cover by the number of distinct column labels
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {B : ℕ → Prop}

def phaseLabels (J : Finset I) (y : I → FiniteLetter m) :=
  (J.image (fun k => (y k).2)).card

def phaseEvent (f : FiniteTable m) (S J : Finset I) (B : ℕ → Prop)
    (z : Assignment 2 I (FiniteLetter m)) :=
  finiteHit f S J z ∧ B (phaseLabels J (z 0))

def phaseGrid (f : FiniteTable m) (S J : Finset I) (B : ℕ → Prop)
    (y : I → FiniteLetter m) :=
  if B (phaseLabels J y) then finiteGrid f S J y else 0

def phaseChance (f : FiniteTable m) (q : Law (Fin 3)) (S J : Finset I) (B : ℕ → Prop) :=
  (iid I (finiteSplit m q)).av (phaseGrid f S J B)

def phaseCharge (f : FiniteTable m) (q : Law (Fin 3)) (S J : Finset I)
    (h P : ℝ) (B : ℕ → Prop) :=
  (h/P)^S.card*phaseChance f q S J B

def phaseCost (f : FiniteTable m) (q : Law (Fin 3)) (S J : Finset I) (h P : ℝ) :=
  phaseCharge f q ∅ J h P (· ≤ 1) + phaseCharge f q S J h P (2 ≤ ·)

omit [Fintype I] [DecidableEq I] [NeZero m] in
theorem phase_local {f : FiniteTable m} {z x : Assignment 2 I (FiniteLetter m)}
    (g : pin (sides S J) z x) : phaseEvent f S J B x ↔ phaseEvent f S J B z := by
  have u : J.image (fun k => (x 0 k).2) = J.image (fun k => (z 0 k).2) :=
    image_congr fun k hk => by rw [g 0 k hk]
  rw [phaseEvent,phaseEvent,phaseLabels,phaseLabels,u,finite_hit_local (f:=f) (U:=S) (J:=J) (x:=x) (z:=z) g]

theorem phase_prior (q w : Law (Fin 3)) (f : FiniteTable m)
    (S J : Finset I) (B : ℕ → Prop) :
    (Paths.prior (sides (finiteSplit m q) (finiteSplit m w))).mass (phaseEvent f S J B) =
      (q.mass (fun r => r ≠ 1))^S.card * phaseChance f w S J B := by
  rw [prior_average]
  change (iid I (finiteSplit m q)).av (fun x => (iid I (finiteSplit m w)).mass
    (fun y => phaseEvent f S J B (sides x y))) = _
  rw [mass_flip _ _ (fun x y => phaseEvent f S J B (sides x y)),phaseChance,
    ← Law.av_scale]
  apply Law.av_congr
  intro y _
  by_cases t : B (phaseLabels J y)
  · simp only [phaseEvent,sides,t,and_true,phaseGrid,if_true]
    exact finite_slice q f S J y
  simp only [phaseEvent,sides,if_true,t,and_false,phaseGrid,if_false,mul_zero]
  exact Law.mass_empty _ (fun _ h => h)

end FormalResearch.Discrete.Paths.Fan
