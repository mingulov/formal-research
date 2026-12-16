import FormalResearch.Discrete.FanTestEarlier

/-!
# The fork ledger closes

The row mean is exactly one third for either rule.
The exempt and outside words together spend three quarters
of the unit budget at this density.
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


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}


theorem test_density (h : a₁ ≠ a₂) (l : 2 < Fintype.card I) (δ : ZMod 2) :
    Paths.density (sides (tagEarlier h) (tagLater a₁ a₂)) (parityRule a₁ a₂ δ) = 1/3 := by
  rw [← row_mean]
  change ∑ i, (tagEarlier h).p i * tagDegree a₁ a₂ δ i = _
  have g : tagDegree a₁ a₂ δ = tagDegree a₁ a₂ 0 := by
    fin_cases δ
    · rfl
    exact (tag_invariant l a₁ a₂).1.symm
  have t : tagDegree a₁ a₂ 0 (.inl 0) = 1 := by
    change (tagLater a₁ a₂).mass (fun _ => True) = 1
    simp [Law.mass,Law.av,Law.total]
  have u : tagDegree a₁ a₂ 0 (.inl 1) = 1/6 := later_common h
  have v : tagDegree a₁ a₂ 0 (.inl 2) = 1/48 := (later_plain a₁ a₂).1
  have w : tagDegree a₁ a₂ 0 (.inl 3) = 1/6 - markerSize I := (later_plain a₁ a₂).2
  rw [g,tag_sum h,t,u,v,w]
  have d : 1/6 - markerSize I - 1/48 ≠ 0 := by linarith [(marker_bounds I).2.1]
  have y : tagWide a₁ a₂ * (1/6 - markerSize I - 1/48) =
      tagSpare a₁ a₂ - tagReserve a₁ a₂ * (1/48) := div_mul_cancel₀ _ d
  unfold tagSpare at y
  linarith only [y]

theorem plain_cost (a b : I) (δ : ZMod 2) {i : Fin 6} (n : i ≠ 0) :
    tagCost a b δ (.inl i) = 0 := by
  unfold tagCost
  rw [if_neg (show ¬exemptType a b (.inl i) from n)]
  have g : (fun y => twoTable a b δ (.inl i) y ∧ inCommon a b y) =
      twoTable a b δ (.inl i) := by
    funext y
    exact propext (and_iff_left_of_imp (test_plain a b i n y))
  simp [exitFraction,g]

theorem test_bill (h : a₁ ≠ a₂) (l : 2 < Fintype.card I) (δ : ZMod 2) :
    outsideBill (tagEarlier h) (tagLater a₁ a₂) (twoTable a₁ a₂ δ)
      (inCommon a₁ a₂) (exemptType a₁ a₂) (1/3) 2 = 1/4 := by
  change ∑ i, (tagEarlier h).p i * tagCost a₁ a₂ δ i = _
  have g : tagCost a₁ a₂ δ = tagCost a₁ a₂ 0 := by
    fin_cases δ
    · rfl
    exact (tag_invariant l a₁ a₂).2.symm
  have t : tagCost a₁ a₂ 0 (.inl 0) = 1 := if_pos rfl
  rw [g,tag_sum h,t,plain_cost _ _ _ (by decide : (1:Fin 6) ≠ 0),
    plain_cost _ _ _ (by decide : (2:Fin 6) ≠ 0),plain_cost _ _ _ (by decide : (3:Fin 6) ≠ 0)]
  unfold tagHigh
  ring

theorem test_nonunit (h : a₁ ≠ a₂) (l : 2 < Fintype.card I) (e : Even (Fintype.card I)) :
    ¬Atomic (starCopies 1 2) (sides (tagEarlier h) (tagLater a₁ a₂))
      (parityRule a₁ a₂ 0) 1 := by
  apply negative_fork h e (by norm_num : (0:ℝ) < 1/3) (test_density h l 0)
    (core_bounds I).2 (later_pos _ _ _ _) (later_pos _ _ _ _)
  rw [test_bill h l,later_common h]
  norm_num
end FormalResearch.Discrete.Paths.Fan
