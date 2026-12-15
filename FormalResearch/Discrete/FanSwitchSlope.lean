import FormalResearch.Discrete.FanSwitchCost

/-!
# Finding the large logarithmic price change along a switch path

The selected two endpoints keep exactly the same margins as
the entire path. This pair need not straddle the unit threshold.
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


theorem mask_slope [Nonempty X] (k : ℕ) (h : 0 < k) (t : k ≤ n^2)
    (z : Fintype.card X ≤ n) (F : ((Fin 2 → X) → Prop) → ℝ)
    (l : 0 < L) :
    let p := fun _ : Fin 2 => uniform X
    let r := flipMask L₁ L₀ ∅
    let s := flipMask L₁ L₀ univ
    Paths.density p r = P → ActiveLetters p r → L ≤ F r - F s →
    ∃ R S, SwitchBudget k R S ∧ ActiveLetters p R ∧ Paths.density p R = P ∧
      (L/2)*k/(n:ℝ)^2 ≤ F R - F S := by
  intro p r s e a v
  obtain ⟨M,N,u,w,g⟩ := switch_chunk (fun T => F (flipMask L₁ L₀ T))
    h t ((mask_count L₁ L₀).trans (Nat.pow_le_pow_left z 2)) l v
  obtain ⟨x,y,z⟩ := mask_constant L₁ L₀ M
  refine ⟨_,_,mask_path L₁ L₀ u w,?_,z.trans e,g⟩
  intro i
  rw [x,y]
  exact a i

theorem flip_slope [Nonempty X] (h : 0 < k) (t : k ≤ n^2)
    (j : Fintype.card X ≤ n) (F : ((Fin 2 → X) → Prop) → ℝ)
    (hp : 0 < P) (g : FlipRoom P b a τ u) (s : SlotRoom b u)
    (e : (fun j => (uniform X).map (f j)) = sides (exactSix g) (lateSix s)) :
    let w := sides (exactSix g) (lateSix s)
    let L := logTariff d w (predicateSix (trimSix blockSix)) -
      logTariff d w (predicateSix (trimSix spreadSix))
    let p := fun _ : Fin 2 => uniform X
    0 < L → (∀ R, Paths.density p R = P → |F R - logTariff d p R| ≤ L/4) →
    ∃ R S, SwitchBudget k R S ∧ ActiveLetters p R ∧ Paths.density p R = P ∧
      (L/4)*k/(n:ℝ)^2 ≤ F R - F S := by
  intro w L p v o
  have z₁ : (uniform X).map (f 1) = exactSix g := congrFun e 1
  have z₀ : (uniform X).map (f 0) = lateSix s := congrFun e 0
  obtain ⟨A,_,⟨a⟩⟩ := pair_uniform (f 1) 2 3 (by decide)
    (by rw [z₁]; exact g.1.2.2.1) (by rw [z₁]; rfl)
  obtain ⟨B,_,⟨b⟩⟩ := pair_uniform (f 0) 4 2 (by decide)
    (by rw [z₀]; exact s.1) (by rw [z₀]; rfl)
  obtain ⟨i,r⟩ := flip_density g s
  rw [show L/4 = L/2/2 by ring]
  apply mask_slope a b k h t j F (half_pos v)
  · rw [mask_empty,coarse_density,e,i]
  · intro j
    rw [mask_empty,cloned_row,cloned_column,e]
    exact ⟨(flip_active g s (f 1 j)).1,(flip_active g s (f 0 j)).2⟩
  have kl := o (flipMask a b ∅) (by unfold p; rw [mask_empty,coarse_density,e,i])
  have kr := o (flipMask a b univ) (by unfold p; rw [mask_full,coarse_density,e,r])
  unfold p at kl kr
  rw [mask_empty,tariff_clones _ _ _ (by rw [e,i]; exact hp),e] at kl
  rw [mask_full,tariff_clones _ _ _ (by rw [e,r]; exact hp),e] at kr
  rw [mask_empty,mask_full]
  have z : L = logTariff d w (predicateSix (trimSix blockSix)) -
      logTariff d w (predicateSix (trimSix spreadSix)) := rfl
  unfold w at z
  linarith only [(abs_le.mp kl).1,(abs_le.mp kr).2,z]
end FormalResearch.Discrete.Paths.Fan
