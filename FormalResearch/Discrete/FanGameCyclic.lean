import FormalResearch.Discrete.FanGameParameters

/-!
# Realizing the obstruction with a translated incidence mask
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

abbrev GameLetter (m : ℕ) := Bool × Fin m

def gameLaw (m : ℕ) [NeZero m] (p : Law Bool) := p.independent (uniform (Fin m))

def gameRel (S : Finset (Fin m)) (z : Fin 2 → GameLetter m) :=
  if (z 0).1 then (z 1).1 = true else (z 1).1 = false ∨ (z 1).2+(z 0).2 ∈ S

theorem game_shift (S : Finset (Fin m)) (j : Fin m) :
    (uniform (Fin m)).mass (fun i => i+j ∈ S) = (S.card:ℝ)/m := by
  have e := Law.mass_map (uniform (Fin m)) (Equiv.addRight j) (fun x => x ∈ S)
  rw [uniform_equiv,finite_uniform] at e
  exact e.symm

theorem game_coin (n : 0 ≤ h) (l : h ≤ 1) (G : GameLetter m → Prop) :
    (gameLaw m (coin h n l)).mass G =
      h*(uniform (Fin m)).mass (fun j => G (true,j)) +
      (1-h)*(uniform (Fin m)).mass (fun j => G (false,j)) := by
  rw [gameLaw,Law.independent_mass,Law.av]
  simp [coin,add_comm]

theorem game_columns (n : 0 ≤ h) (l : h ≤ 1) (S : Finset (Fin m)) (y : GameLetter m) :
    brushCol (gameRel S) (gameLaw m (coin h n l)) y =
      if y.1 then h else 1-h+h*((S.card:ℝ)/m) := by
  change (gameLaw m _).mass (fun x => gameRel S (sides x y)) = _
  rw [game_coin]
  cases y with
  | mk a j =>
    cases a
    · simp [gameRel,sides,game_shift]
      simp [Law.mass,Law.av_const,add_comm]
    simp [gameRel,sides,Law.mass,Law.av_const]

theorem game_rows (n : 0 ≤ β) (l : β ≤ 1) (S : Finset (Fin m)) (x : GameLetter m)
    (t : x.1 = true) :
    brushRow (gameRel S) (gameLaw m (coin β n l)) x =
      β+(1-β)*((S.card:ℝ)/m) := by
  change (gameLaw m _).mass (fun y => gameRel S (sides x y)) = _
  rw [game_coin]
  have a : (uniform (Fin m)).mass (fun i => x.2+i ∈ S) = (S.card:ℝ)/m := by
    simpa only [add_comm] using game_shift S x.2
  simp [gameRel,sides,t,a]
  simp [Law.mass,Law.av_const]

theorem game_density (n : 0 ≤ h) (l : h ≤ 1) (t : 0 ≤ β) (v : β ≤ 1)
    (S : Finset (Fin m)) :
    Paths.density (sides (gameLaw m (coin h n l)) (gameLaw m (coin β t v))) (gameRel S) =
      β*h+(1-β)*(1-h+h*((S.card:ℝ)/m)) := by
  rw [← (brush_means _ _).2]
  change (gameLaw m (coin β t v)).av (brushCol (gameRel S) (gameLaw m (coin h n l))) = _
  rw [gameLaw,Law.independent_av,Law.av]
  simp only [game_columns]
  simp [coin,Law.av_const]

end FormalResearch.Discrete.Paths.Fan
