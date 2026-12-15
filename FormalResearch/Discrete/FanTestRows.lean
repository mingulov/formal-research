import FormalResearch.Discrete.FanTestCommon

/-!
# A dichotomy by marker bits

An unmarked row can pay every accepted mixed pair. A marked
row can pay its entire budget using only outside letters.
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


theorem quiet_degree (h : a₁ ≠ a₂) (i : I) (x : EvenTag I) (u : quietTag a₁ a₂ x) :
    (tagLater a₁ a₂).mass (tagRow a₁ a₂ ξ i x) ≤ 1/3 := by
  refine le_trans (Law.mass_le _ ?_) (later_max h).le
  rintro (l|⟨j,y⟩) g
  · exact Or.inl (congrArg Sum.inl g)
  right
  by_cases z : inTrade a₁ a₂ j
  · exact z
  simp [tagRow,z,u j z] at g

theorem loud_degree (a b i : I) (x : EvenTag I) (u : ¬quietTag a b x) :
    1/3 ≤ (tagLater a b).mass (fun y => tagRow a b ξ i x y ∧ ¬inCommon a b y) := by
  unfold quietTag at u
  push Not at u
  obtain ⟨j,h,z⟩ := u
  have n : x.val j = 1 := by
    generalize x.val j = v at z ⊢
    fin_cases v
    · exact False.elim (z rfl)
    rfl
  refine le_trans (later_marker a b j h).ge (Law.mass_le _ ?_)
  intro y f
  rcases f with rfl|f
  · simp [tagRow,inCommon]
  obtain ⟨w,rfl⟩ := cluster_eq f
  simp [tagRow,h,n,inCommon]

theorem later_plain (a b : I) :
    (tagLater a b).mass (plainRow a b 2) = 1/48 ∧
    (tagLater a b).mass (plainRow a b 3) = 1/6-markerSize I := by
  constructor
  · change (tagLater a b).mass (fun y => y = .inl 0) = _
    rw [Law.mass_single]; rfl
  change (tagLater a b).mass (fun y => y = .inl 0 ∨ y = .inl 1) = _
  unfold tagLater
  rw [flatLaw_mass (fun i => i=0 ∨ i=1) (fun _ => False) _ (by simp) (by simp)]
  rw [← sum_subset (subset_univ ({0,1} : Finset (Fin 6))) (by
    intro i _ z
    exact if_neg (by simpa using z)),sum_pair (by decide : (0 : Fin 6) ≠ 1)]
  rw [if_pos (Or.inl rfl),if_pos (Or.inr rfl)]
  simp only [if_false,sum_const_zero,add_zero]
  change 1/48 + (7/48-markerSize I) = _
  ring
end FormalResearch.Discrete.Paths.Fan
