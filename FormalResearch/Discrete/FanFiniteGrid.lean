import FormalResearch.Discrete.FanFiniteMatrix

/-!
# The charged all-high grid with its sector mass factored out
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m]

def finiteHigh (G : Fin 3 → Prop) (J : Finset I) (y : I → FiniteLetter m) :=
  ∀ j ∈ J, G (y j).1

def finiteAccept (f : FiniteTable m) (J : Finset I) (y : I → FiniteLetter m)
    (x : Fin m) := ∀ j ∈ J, f (x,(y j).2) = true

def finiteHit (f : FiniteTable m) (U J : Finset I) (z : Assignment 2 I (FiniteLetter m)) :=
  finiteHigh (fun r => r = 0) J (z 0) ∧ ∀ i ∈ U,
    (z 1 i).1 ≠ 1 ∧ finiteAccept f J (z 0) (z 1 i).2

def finiteGrid (f : FiniteTable m) (U J : Finset I) (y : I → FiniteLetter m) :=
  if finiteHigh (fun r => r = 0) J y then
    (iid I (uniform (Fin m))).mass (fun x => ∀ i ∈ U, finiteAccept f J y (x i)) else 0

def finiteChance (f : FiniteTable m) (q : Law (Fin 3)) (U J : Finset I) :=
  (iid I (finiteSplit m q)).av (finiteGrid f U J)

theorem finite_many (q : Law V) (U : Finset I) (B : V → Prop) :
    (iid I q).mass (fun x => ∀ i ∈ U, B (x i)) = q.mass B ^ U.card :=
  cluster_zone_mass (sides q q) U B

theorem finite_slice (q : Law (Fin 3)) (f : FiniteTable m)
    (U J : Finset I) (y : I → FiniteLetter m) :
    (iid I (finiteSplit m q)).mass (fun x => finiteHit f U J (sides x y)) =
      (q.mass (fun r => r ≠ 1))^U.card * finiteGrid f U J y := by
  unfold finiteGrid
  by_cases t : finiteHigh (fun r => r = 0) J y
  · rw [if_pos t]
    let B (x : FiniteLetter m) := x.1 ≠ 1 ∧ finiteAccept f J y x.2
    have e : (fun x => finiteHit f U J (sides x y)) = fun x => ∀ i ∈ U, B (x i) := by
      funext x
      exact propext (and_iff_right t)
    rw [e,finite_many _ U B,finite_many _ U (finiteAccept f J y)]
    have a : (finiteSplit m q).mass B = q.mass (fun r => r ≠ 1) *
        (uniform (Fin m)).mass (finiteAccept f J y) :=
      finite_two q _ (fun r => r ≠ 1) _
    rw [a,mul_pow]
  rw [if_neg t,mul_zero]
  exact Law.mass_empty _ (fun _ e => t e.1)

theorem finite_prior (q w : Law (Fin 3)) (f : FiniteTable m)
    (U J : Finset I) :
    (Paths.prior (sides (finiteSplit m q) (finiteSplit m w))).mass (finiteHit f U J) =
      (q.mass (fun r => r ≠ 1))^U.card * finiteChance f w U J := by
  rw [prior_average]
  change (iid I (finiteSplit m q)).av (fun x => (iid I (finiteSplit m w)).mass
    (fun y => finiteHit f U J (sides x y))) = _
  rw [mass_flip _ _ (fun x y => finiteHit f U J (sides x y)),finiteChance,← Law.av_scale]
  exact Law.av_congr _ (fun _ _ => finite_slice q f U J _)

end FormalResearch.Discrete.Paths.Fan
