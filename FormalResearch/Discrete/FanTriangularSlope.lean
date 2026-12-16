import FormalResearch.Discrete.FanTriangularRate

/-!
# Grouping switches without a preferred orientation

The probe gap can have either sign for a signed score.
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


theorem score_clones (v : Mobile m P → ℝ) (p : Fin 2 → Law X) (f : Fin 2 → X → V)
    (R : (Fin 2 → V) → Prop) (h : 0 < Paths.density (fun j => (p j).map (f j)) R) :
    logScore v p (fun z => R (act f z)) = logScore v (fun j => (p j).map (f j)) R := by
  unfold logScore
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (tariff_clones p f R h)

theorem signed_slope [Nonempty X] (h : 0 < k) (t : k ≤ n^2)
    (z : Fintype.card X ≤ n) (F : ((Fin 2 → X) → Prop) → ℝ)
    (l : 0 < L) :
    let p := fun _ : Fin 2 => uniform X
    let r := flipMask L₁ L₀ ∅
    let s := flipMask L₁ L₀ univ
    Paths.density p r = P → ActiveLetters p r → L ≤ |F r - F s| →
    ∃ R S, SwitchBudget k R S ∧ ActiveLetters p R ∧ Paths.density p R = P ∧
      (L/2)*k/(n:ℝ)^2 ≤ |F R - F S| := by
  intro p r s e a v
  rcases le_abs.mp v with m|m
  · obtain ⟨R,S,u,w,x,y⟩ := mask_slope L₁ L₀ k h t z F l e a m
    exact ⟨R,S,u,w,x,y.trans (le_abs_self _)⟩
  obtain ⟨R,S,u,w,x,y⟩ := mask_slope L₁ L₀ k h t z (fun R => -F R) l e a
    (by change L ≤ -F r - -F s; linarith only [m])
  refine ⟨R,S,u,w,x,y.trans ?_⟩
  simp only [neg_sub_neg,abs_sub_comm (F R)]
  exact le_abs_self _

theorem signed_stability {x₀ y₀ : ℝ}
    (l : 4*c ≤ |x₀-y₀|) (h : |x-x₀| ≤ c) (k : |y-y₀| ≤ c) :
    2*c ≤ |x-y| := by
  have v := abs_sub_le x₀ x y
  have w := abs_sub_le x₀ y y₀
  rw [abs_sub_comm x₀ x] at v
  linarith only [v,w,h,k,l]
end FormalResearch.Discrete.Paths.Fan
