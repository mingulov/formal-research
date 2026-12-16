import FormalResearch.Discrete.FanTestMismatch

/-!
# The classical minimum volume bound for nonempty trades

A direct induction splits at a coordinate distinguishing
two discrepancies. See Ghorbani et al., arXiv:1810.02296,
Lemma 4, for the trade bound and earlier references.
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


omit [Fintype X] in
theorem test_volume (h : TestCounts k U₀ V₀ F₁ F₂) (e : occurrences U₀ F₁ o ≠ occurrences V₀ F₂ o) :
    2^k ≤ U₀.card := by
  induction k generalizing U₀ V₀ o with
  | zero =>
    have n := test_total h
    rw [pow_zero]
    by_contra x
    have u : U₀.card = 0 := by omega
    have v : V₀.card = 0 := by omega
    rw [card_eq_zero.mp u,card_eq_zero.mp v] at e
    simp [occurrences] at e
  | succ k ih =>
    obtain ⟨x,n,g⟩ := other_mismatch (test_total h) e
    obtain ⟨i,l⟩ := Function.ne_iff.mp n
    have s (y : I → Bool) (t : occurrences U₀ F₁ y ≠ occurrences V₀ F₂ y) (a : Bool)
        (b : y i = a) : 2^k ≤ (U₀.filter (fun z => F₁ z i = a)).card := by
      have m : TestCounts k (U₀.filter (fun z => F₁ z i = a))
          (V₀.filter (fun z => F₂ z i = a)) F₁ F₂ := by
        cases a
        · exact test_false h _
        exact test_true h _
      apply ih (o:=y) m
      rwa [occurrence_slice _ _ _ _ _ b,occurrence_slice _ _ _ _ _ b]
    have r := card_filter_add_card_filter_not (s:=U₀) (fun z => F₁ z i = true)
    simp only [Bool.not_eq_true] at r
    have a := s x g _ rfl
    have b := s o e _ rfl
    rw [pow_succ]
    cases z : x i <;> cases w : o i <;> rw [z,w] at l <;>
      first | contradiction | (rw [z] at a; rw [w] at b; omega)

theorem tests_permute (h : TestCounts k univ univ F₁ F₂) (n : Fintype.card X < 2^k) :
    ∃ σ : Equiv.Perm X, ∀ x, F₂ (σ x) = F₁ x := by
  have t (w : I → Bool) : Fintype.card {x // F₁ x = w} = Fintype.card {x // F₂ x = w} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    by_contra y
    have l := test_volume h (o:=w) y
    rw [card_univ] at l
    exact n.not_ge l
  let f := fun y => Fintype.equivOfCardEq (t y)
  exact ⟨Equiv.ofFiberEquiv f,fun x => (f (F₁ x) ⟨x,rfl⟩).property⟩
end FormalResearch.Discrete.Paths.Fan
