import FormalResearch.Discrete.FanTestSlices

/-!
# A discrepancy must occur in two distinct columns

Equal total sizes ensure that a nonzero signed difference
of column multiplicities has at least two support points.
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


def occurrences (U : Finset X) (F : X → I → Bool) (x : I → Bool) :=
  (U.filter (fun y => F y = x)).card

omit [Fintype X] in
theorem occurrences_total (U : Finset X) (F : X → I → Bool) :
    ∑ y, occurrences U F y = U.card := by
  exact (card_eq_sum_card_fiberwise (s:=U) (t:=univ) (f:=F) (fun _ _ => mem_univ _)).symm

omit [Fintype X] in
theorem other_mismatch (n : U₀.card = V₀.card)
    (e : occurrences U₀ F₁ o ≠ occurrences V₀ F₂ o) :
    ∃ x ≠ o, occurrences U₀ F₁ x ≠ occurrences V₀ F₂ x := by
  by_contra! h
  have t := (occurrences_total U₀ F₁).trans (n.trans (occurrences_total V₀ F₂).symm)
  rw [← sum_erase_add _ _ (mem_univ o),← sum_erase_add _ (occurrences V₀ F₂) (mem_univ o)] at t
  have y : ∑ x ∈ univ.erase o, occurrences U₀ F₁ x =
      ∑ x ∈ univ.erase o, occurrences V₀ F₂ x :=
    sum_congr rfl fun x u => h x (mem_erase.mp u).1
  rw [y,add_right_inj] at t
  exact e t

omit [Fintype X] [DecidableEq I] in
theorem occurrence_slice (U : Finset X) (F : X → I → Bool) (x : I → Bool)
    (i : I) (y : Bool) (h : x i = y) :
    occurrences (U.filter (fun t => F t i = y)) F x = occurrences U F x := by
  unfold occurrences
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro t _
  exact ⟨And.right,fun e => ⟨by rw [e,h],e⟩⟩
end FormalResearch.Discrete.Paths.Fan
