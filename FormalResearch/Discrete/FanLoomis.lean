import FormalResearch.Discrete.FanRefresh

/-!
# Functional Loomis–Whitney on a finite product law

For nonnegative scores wᵢ missing slot i, an upper bound on
f^(s−1) by their product is inherited by the expectations.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


theorem projected_product (a : Law V) {U : Finset I} (hs : 2 ≤ U.card)
    {f : (I → V) → ℝ} (hf : ∀ x, 0 ≤ f x) {w : I → (I → V) → ℝ}
    (hw : ∀ i ∈ U, ∀ x, 0 ≤ w i x) (miss : ∀ i ∈ U, Sees (U.erase i) (w i))
    (h : ∀ x, f x ^ (U.card-1) ≤ ∏ i ∈ U, w i x) {T : Finset I} (t : T ⊆ U) :
    ∀ x, refresh a T f x ^ (U.card-1) ≤ ∏ i ∈ U, refresh a T (w i) x := by
  induction T using Finset.induction_on with
  | empty => simpa only [refresh_empty] using h
  | @insert j T hj ih =>
    obtain ⟨v,u⟩ := insert_subset_iff.mp t
    intro x
    let W (i : I) (y : I → V) := refresh a T (w i) (splice {j} x y)
    let F (y : I → V) := refresh a T f (splice {j} x y)
    have card := card_erase_of_mem v
    have e (y : I → V) : W j y = refresh a T (w j) x := omit_refresh a T (miss j v) x y
    have b (y : I → V) : F y ^ (U.erase j).card ≤ refresh a T (w j) x * ∏ i ∈ U.erase j, W i y := by
      rw [card,← e y,mul_prod_erase U (fun i => W i y) v]
      exact ih u _
    have c := holder_step (iid I a) (show 0 < (U.erase j).card by omega)
      (refresh_nn a T (hw j v) x) (fun _ => refresh_nn a T hf _)
      (fun i h _ => refresh_nn a T (hw i (mem_of_mem_erase h)) _) b
    rw [card] at c
    have k : refresh a (insert j T) (w j) x = refresh a T (w j) x := by
      rw [refresh_insert a hj]
      change (iid I a).av (W j) = _
      exact (Law.av_congr _ (fun y _ => e y)).trans (Law.av_const _ _)
    rw [← mul_prod_erase _ _ v,k]
    simp only [refresh_insert a hj]
    exact c

theorem loomis_whitney (a : Law V) {U : Finset I} (hs : 2 ≤ U.card)
    {f : (I → V) → ℝ} (hf : ∀ x, 0 ≤ f x) (see : Sees U f)
    {w : I → (I → V) → ℝ} (hw : ∀ i ∈ U, ∀ x, 0 ≤ w i x)
    (miss : ∀ i ∈ U, Sees (U.erase i) (w i))
    (h : ∀ x, f x ^ (U.card-1) ≤ ∏ i ∈ U, w i x) :
    (iid I a).av f ^ (U.card-1) ≤ ∏ i ∈ U, (iid I a).av (w i) := by
  obtain ⟨x,_⟩ := (iid I a).exists_pos
  have b := projected_product a hs hf hw miss h (Subset.rfl : U ⊆ U) x
  rw [refresh_on a see] at b
  refine b.trans_eq (prod_congr rfl ?_)
  intro i hi
  exact refresh_on a (fun x y e => miss i hi x y (fun j h => e j (mem_of_mem_erase h))) x

end FormalResearch.Discrete.Paths.Fan
