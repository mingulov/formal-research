import FormalResearch.Discrete.FanResponseDecode

/-!
# Orders of indexed intersection tests

Restricting to either value of one coordinate preserves all
positive intersection counts one order lower. This needs
no assumptions on distinct columns.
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


variable {F₁ F₂ : X → I → Bool} {U₀ V₀ : Finset X} {o : I → Bool}


def allOnes (S : Finset I) (x : I → Bool) := ∀ i ∈ S, x i = true

def TestCounts (k : ℕ) (U V : Finset X) (F G : X → I → Bool) :=
  ∀ S : Finset I, S.card ≤ k →
    (U.filter (fun x => allOnes S (F x))).card = (V.filter (fun y => allOnes S (G y))).card

omit [Fintype X] [Fintype I] [DecidableEq I] in
theorem test_total (h : TestCounts k U₀ V₀ F₁ F₂) : U₀.card = V₀.card := by
  simpa [allOnes] using h ∅ (by simp)

omit [Fintype X] [Fintype I] in
theorem test_true (h : TestCounts (k+1) U₀ V₀ F₁ F₂) (i : I) :
    TestCounts k (U₀.filter (fun x => F₁ x i = true)) (V₀.filter (fun x => F₂ x i = true)) F₁ F₂ := by
  intro S s
  rw [filter_filter,filter_filter]
  have e (U : Finset X) (F : X → I → Bool) :
      U.filter (fun x => F x i = true ∧ allOnes S (F x)) =
      U.filter (fun x => allOnes (insert i S) (F x)) := by
    apply filter_congr
    intro x _; simp [allOnes]
  rw [e U₀ F₁,e V₀ F₂]
  exact h (insert i S) ((card_insert_le _ _).trans (by omega))

omit [Fintype X] [Fintype I] in
theorem test_false (h : TestCounts (k+1) U₀ V₀ F₁ F₂) (i : I) :
    TestCounts k (U₀.filter (fun x => F₁ x i = false)) (V₀.filter (fun x => F₂ x i = false)) F₁ F₂ := by
  intro S s
  have a := test_true h i S s
  have b := h S (by omega)
  have x := card_filter_add_card_filter_not (s:=U₀.filter (fun x => allOnes S (F₁ x)))
    (fun x => F₁ x i = true)
  have y := card_filter_add_card_filter_not (s:=V₀.filter (fun x => allOnes S (F₂ x)))
    (fun x => F₂ x i = true)
  simp only [filter_filter,and_comm,Bool.not_eq_true] at x y
  simp only [filter_filter] at a ⊢
  omega
end FormalResearch.Discrete.Paths.Fan
