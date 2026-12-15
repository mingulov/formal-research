import FormalResearch.Discrete.FanTriangularSlope

/-!
# A response bound for every nearby signed score

Allow the score to move by a fixed additive amount at each
endpoint before choosing the chunk of elementary switches.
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

variable {R' : (Fin 2 → V) → Prop} {A B : Type} [Fintype A] [Fintype B]

variable {f : Fin 2 → X → Fin 6}
variable (L₁ : TwinFiber (f 1) 2 3 A) (L₀ : TwinFiber (f 0) 4 2 B)


variable {m : ℕ}


def ScoreResponsive (X : Type) [Fintype X] [Nonempty X] (n k : ℕ)
    (v : Mobile m P → ℝ) (c : ℝ) :=
  let p := uniformPair X
  ∀ F : ((Fin 2 → X) → Prop) → ℝ,
      (∀ R, Paths.density p R = P → |F R - logScore v p R| ≤ c) →
      ∃ R S, SwitchBudget k R S ∧ ActiveLetters p R ∧ Paths.density p R = P ∧
        c*k/(n:ℝ)^2 ≤ |F R - F S|

theorem score_lift [Nonempty X] (h : 0 < k) (t : k ≤ n^2)
    (j : Fintype.card X ≤ n) (hp : 0 < P) (g : FlipRoom P b a τ u) (s : SlotRoom b u)
    (e : (fun j => (uniform X).map (f j)) = sides (exactSix g) (lateSix s))
    (v : Mobile m P → ℝ) (t₀ : 0 < c)
    (l : 4*c ≤ |testScore v (sides (exactSix g) (lateSix s))|) :
    ScoreResponsive X n k v c := by
  intro F o
  have z₁ : (uniform X).map (f 1) = exactSix g := congrFun e 1
  have z₀ : (uniform X).map (f 0) = lateSix s := congrFun e 0
  obtain ⟨A,_,⟨a⟩⟩ := pair_uniform (f 1) 2 3 (by decide)
    (by rw [z₁]; exact g.1.2.2.1) (by rw [z₁]; rfl)
  obtain ⟨B,_,⟨b⟩⟩ := pair_uniform (f 0) 4 2 (by decide)
    (by rw [z₀]; exact s.1) (by rw [z₀]; rfl)
  obtain ⟨i,r⟩ := flip_density g s
  rw [show c = 2*c/2 by ring]
  apply signed_slope a b h t j F (by positivity : 0 < 2*c)
  · rw [mask_empty,coarse_density,e,i]
  · intro j
    rw [mask_empty,cloned_row,cloned_column,e]
    exact ⟨(flip_active g s (f 1 j)).1,(flip_active g s (f 0 j)).2⟩
  have kl := o (flipMask a b ∅) (by unfold uniformPair; rw [mask_empty,coarse_density,e,i])
  have kr := o (flipMask a b univ) (by unfold uniformPair; rw [mask_full,coarse_density,e,r])
  unfold uniformPair at kl kr
  rw [mask_empty,score_clones _ _ _ _ (by rw [e,i]; exact hp),e] at kl
  rw [mask_full,score_clones _ _ _ _ (by rw [e,r]; exact hp),e] at kr
  rw [mask_empty,mask_full]
  rw [testScore_eq] at l
  exact signed_stability l kl kr
end FormalResearch.Discrete.Paths.Fan
