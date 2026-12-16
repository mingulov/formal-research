import FormalResearch.Discrete.FanFiniteBudget

/-!
# A finite target with a random high-label incidence matrix
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

abbrev FiniteLetter (m : ℕ) := Fin 3 × Fin m
abbrev FiniteTable (m : ℕ) := Fin m × Fin m → Bool

variable {m : ℕ} [NeZero m]

def finiteSplit (m : ℕ) [NeZero m] (q : Law (Fin 3)) := q.independent (uniform (Fin m))

def finiteRel (f : FiniteTable m) (z : Fin 2 → FiniteLetter m) :=
  if (z 0).1 = 0 then (z 1).1 ≠ 1 ∧ f ((z 1).2,(z 0).2) = true
  else (z 1).1 ≠ 2

def finiteMean (m : ℕ) [NeZero m] (f : FiniteTable m) :=
  (uniform (Fin m)).av (fun y => (uniform (Fin m)).mass (fun x => f (x,y) = true))

theorem finite_first (m : ℕ) [NeZero m] (q : Law (Fin 3)) (G : Fin 3 → Prop) :
    (finiteSplit m q).mass (fun x => G x.1) = q.mass G := by
  rw [finiteSplit,Law.independent_mass]
  apply Law.av_congr
  intro x _
  by_cases h : G x <;> simp [Law.mass,h,Law.av_const]

theorem finite_two {X Y : Type} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (G : X → Prop) (H : Y → Prop) :
    (p.independent q).mass (fun z => G z.1 ∧ H z.2) = p.mass G*q.mass H := by
  rw [Law.independent_mass,mul_comm]
  conv_rhs => rw [Law.mass,Law.mass,← Law.av_scale]
  apply Law.av_congr
  intro x _
  by_cases h : G x
  · simp [h,Law.mass]
  simp [h,Law.mass,Law.av_const]

theorem finite_degree (f : FiniteTable m) (q : Law (Fin 3)) (n : 0 ≤ β) (l : β ≤ 1) :
    Paths.density (sides (finiteSplit m q) (finiteSplit m (overlapLater β n l))) (finiteRel f) =
      (1-β)*q.mass (fun r => r ≠ 2) +
        β * (q.mass (fun r => r ≠ 1) * finiteMean m f) := by
  rw [← column_mean]
  change (finiteSplit m _).av (fun v => (finiteSplit m q).mass
    (fun x => finiteRel f (sides x v))) = _
  rw [finiteSplit,Law.independent_av,Law.av_comm]
  simp only [finiteMean,← Law.av_scale]
  conv_rhs => lhs; rw [← (uniform (Fin m)).av_const (_*_)]
  rw [← Law.av_add]
  apply Law.av_congr
  intro y _
  have e : (finiteSplit m q).mass (fun x => finiteRel f (sides x (0,y))) =
      q.mass (fun r => r ≠ 1) * (uniform (Fin m)).mass (fun x => f (x,y) = true) := by
    simpa [finiteRel,sides,finiteSplit] using
      finite_two q (uniform (Fin m)) (fun r => r ≠ 1) (fun x => f (x,y) = true)
  have a : (finiteSplit m q).mass (fun x => finiteRel f (sides x (1,y))) =
      q.mass (fun r => r ≠ 2) := by
    simpa [finiteRel,sides] using finite_first m q (fun r => r ≠ 2)
  conv_lhs => rw [Law.av]
  norm_num [overlapLater,Fin.sum_univ_succ,e,a,show (2:Fin 3) ≠ 1 by decide,add_comm]

end FormalResearch.Discrete.Paths.Fan
