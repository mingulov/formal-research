import FormalResearch.Discrete.FanTriangularSmall

/-!
# A triangular collection of fixed-margin probes

Each witness has a positive diagonal log gap and zero at all
lower active degrees. All probes use the same two relations.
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


abbrev ProbeLaw := Fin 2 → Law (Fin 6)
abbrev blockProbe := predicateSix (trimSix blockSix)
abbrev spreadProbe := predicateSix (trimSix spreadSix)

def probeGap (w : ProbeLaw) (d : ℕ) :=
  logTariff d w blockProbe - logTariff d w spreadProbe

def TriTest (d : ℕ) (P : ℝ) (w : ProbeLaw) :=
  (∃ (q τ u : ℚ) (s : SlotRoom (P*(q:ℝ)) u)
      (g : FlipRoom P (P*(q:ℝ)) (exactHigh d P q τ u) τ u), w = sides (exactSix g) (lateSix s)) ∧
  0 < probeGap w d ∧ ∀ t, 2 ≤ t → ¬FullMixed t P → t < d → probeGap w t = 0

theorem triangular_test (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (f : ¬FullMixed d P) : ∃ w, TriTest d P w := by
  obtain ⟨q,r⟩ := flip_window hd hp pl f
  obtain ⟨u,τ,s,g,h,a⟩ := triangular_parameters hd hp pl r
  have v := flip_log_gap hd hp pl (flip_at hd pl f r s g h)
  refine ⟨_,⟨q,τ,u,s,g,rfl⟩,v,?_⟩
  intro t l b k
  have y : unitTop t P q ≤ (exactSix g).p 0 :=
    (unitTop_mono hp r.1 r.2.1 (show t ≤ d-1 by omega)).trans a
  obtain ⟨x,z⟩ := flip_density g s
  have w := two_rows_zero (G₆:=trimSix blockSix) l hp pl b r.1 r.2.1 s rfl rfl y le_rfl x
  have w' := two_rows_zero (G₆:=trimSix spreadSix) l hp pl b r.1 r.2.1 s rfl rfl y le_rfl z
  exact sub_eq_zero.mpr (w.trans w'.symm)
end FormalResearch.Discrete.Paths.Fan
