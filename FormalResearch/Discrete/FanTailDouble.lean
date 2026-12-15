import FormalResearch.Discrete.FanTailTransition

/-!
# One finite doubling already realizes the whole transition

Here both degrees are finite. The largest possible ratio
over n×n tests at the doubling has the same asymptotic
profile as the unrestricted tail oscillation.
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



def doubleResponses (V : Type) [Fintype V] [Nonempty V] (d : ℕ) : Set ℝ :=
  {z | ∃ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R ∧
    Paths.density (uniformPair V) R < 1 ∧ starContrast (uniformPair V) R d (2*d) = z}

def doubleMax (V : Type) [Fintype V] [Nonempty V] (d : ℕ) := sSup (doubleResponses V d)

theorem double_bracket (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) :
    let n := (Fintype.card V:ℝ)
    widthBound n d / widthBound n (2*d) ≤ doubleMax V d ∧ doubleMax V d ≤ widthBound n d := by
  intro n
  have h : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have a : widthBound n d ∈ upperBounds (doubleResponses V d) := by
    rintro _ ⟨R,t,w,rfl⟩
    exact width_upper hd (by omega) t w rfl
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨t,u,y,_⟩ := width_pp h
  have c := hole_density v h
  have b : widthBound n d / widthBound n (2*d) ∈ doubleResponses V d :=
    ⟨oneHole v,(t.trans u).trans_eq c.symm,c.trans_lt y,hole_contrast v h hd (by omega)⟩
  exact ⟨le_csSup ⟨_,a⟩ b,csSup_le ⟨_,b⟩ (fun _ z => a z)⟩

theorem doubling_transition {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    (v : ∀ i, V i) {D : ℕ → ℕ}
    (l : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (h : ∀ᶠ n in atTop, 2 ≤ D n)
    (u : Tendsto (fun n => (D n:ℝ)/(Fintype.card (V n):ℝ)^2 - log (Fintype.card (V n)))
      atTop (𝓝 x)) :
    Tendsto (fun n => doubleMax (V n) (D n)) atTop (𝓝 (1+exp (-x))) ∧
    Tendsto (fun n => starContrast (uniformPair (V n)) (oneHole (v n)) (D n) (2*D n))
      atTop (𝓝 (1+exp (-x))) := by
  obtain ⟨a,b⟩ := width_transition l u
  have g := a.div b one_ne_zero
  rw [div_one] at g
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' g a
      (h.mono fun i y => (double_bracket (V i) y).1)
      (h.mono fun i y => (double_bracket (V i) y).2)
  exact g.congr' (h.mono fun i y => (hole_contrast (v i)
    (by exact_mod_cast (Fintype.one_lt_card (α:=V i))) y (by omega)).symm)
end FormalResearch.Discrete.Paths.Fan
