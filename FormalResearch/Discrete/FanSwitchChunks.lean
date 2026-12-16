import FormalResearch.Discrete.FanSwitchBudget

/-!
# Grouped telescoping without a monotonicity assumption

A nonzero gap over at most n² disjoint transpositions has a
constant fraction of its average slope at every budget k.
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


omit [Fintype X] in
theorem chunk_telescope (F : Finset X → ℝ) (h : 0 < k) (v : 0 < C)
    (u : ∀ M N, M ⊆ N → N.card ≤ M.card+k → F M - F N < C) (T : Finset X) :
    k*(F ∅-F T) < ((T.card:ℝ)+k)*C := by
  have n : (0:ℝ) < k := by exact_mod_cast h
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases le_or_gt T.card k with b|b
    · have a := u ∅ T (empty_subset _) (by simpa using b)
      linarith only [mul_lt_mul_of_pos_left a n,
        mul_nonneg (Nat.cast_nonneg T.card : (0:ℝ) ≤ T.card) v.le]
    obtain ⟨S,j,e⟩ := le_card_iff_exists_subset_card.mp b.le
    have d := ih (T \ S) (sdiff_ssubset j (card_pos.mp (e.symm ▸ h)))
    have t : (T \ S).card + k = T.card := by
      rw [card_sdiff_of_subset j,e,Nat.sub_add_cancel b.le]
    have w := u (T \ S) T sdiff_subset t.symm.le
    have z : ((T \ S).card:ℝ)+k = T.card := by exact_mod_cast t
    rw [z] at d
    linarith only [d,mul_lt_mul_of_pos_left w n]

theorem switch_chunk (F : Finset X → ℝ) (h : 0 < k) (j : k ≤ n^2)
    (b : Fintype.card X ≤ n^2) (l : 0 < L) (g : L ≤ F ∅-F univ) :
    ∃ M N : Finset X, M ⊆ N ∧ N.card ≤ M.card+k ∧
      (L/2)*k/(n:ℝ)^2 ≤ F M-F N := by
  have z : (0:ℝ) < k := by exact_mod_cast h
  have v : (k:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast j
  have u := z.trans_le v
  by_contra! a
  have t := chunk_telescope F h (show 0 < (L/2)*k/(n:ℝ)^2 from div_pos (by positivity) u) a univ
  rw [card_univ] at t
  have c : (Fintype.card X:ℝ) + k ≤ 2*(n:ℝ)^2 :=
    by linarith only [v,show (Fintype.card X:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast b]
  have e := t.trans_le (mul_le_mul_of_nonneg_right c (div_pos (by positivity) u).le)
  rw [← mul_div_assoc,lt_div_iff₀ u] at e
  linarith only [e,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g z.le) u.le]
end FormalResearch.Discrete.Paths.Fan
