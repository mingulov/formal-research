import FormalResearch.Discrete.FanSoftGap

/-!
# The sum of deletion prices

The loss on dropping each summand dominates an exponential
weight times its truncation at the excess. Sum those truncations
before taking expectations.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


omit [DecidableEq I] in
theorem sum_truncate (g : I → ℝ) (n : ∀ i, 0 ≤ g i) (t : 0 ≤ a)
    (u : a ≤ ∑ i, g i) : a ≤ ∑ i, min (g i) a := by
  by_cases e : ∃ i, a ≤ g i
  · obtain ⟨i,h⟩ := e
    have m := single_le_sum (s:=univ) (f:=fun i => min (g i) a)
      (fun i _ => le_min (n i) t) (mem_univ i)
    rwa [min_eq_right h] at m
  have b (i : I) : min (g i) a = g i := min_eq_left (le_of_not_ge (fun z => e ⟨i,z⟩))
  simpa only [b] using (show a ≤ ∑ i, g i from u)

omit [DecidableEq I] in
theorem relief_delete (g : I → ℝ) (n : ∀ i, 0 ≤ g i) (h : 0 ≤ L) :
    let S := ∑ i, g i
    2*relief L S - S + min S L ≤ ∑ i, (relief L S - relief L (S-g i)) := by
  intro S
  rcases le_total S L with e|e
  · rw [min_eq_left e,relief_zero e]
    have z (i : I) : relief L (S-g i) = 0 := relief_zero ((sub_le_self _ (n i)).trans e)
    simp [z]
  have z : 0 ≤ S-L := sub_nonneg.mpr e
  have a : S-L ≤ S := sub_le_self _ h
  have b := mul_le_mul_of_nonneg_left (sum_truncate g n z a) (exp_pos (L-S)).le
  rw [mul_sum] at b
  refine le_trans ?_ (b.trans (sum_le_sum (fun i _ => jump_delete e (g i))))
  rw [min_eq_right e,relief_high e]
  have y := soft_balance z
  rw [neg_sub] at y
  linarith only [y]

def reliefAt (L : ℝ) (f : V → ℝ) (x : I → V) :=
  relief L (∑ i, f (x i))

def usedAt (L : ℝ) (f : V → ℝ) (x : I → V) :=
  min (∑ i, f (x i)) L

omit [Fintype V] in
theorem reset_sum (f : V → ℝ) (x : I → V) (i : I) (a : V) :
    (∑ j, f (Function.update x i a j)) = (∑ j, f (x j))-f (x i)+f a := by
  have t : (∑ j ∈ univ.erase i, f (Function.update x i a j)) =
      ∑ j ∈ univ.erase i, f (x j) := by
    refine sum_congr rfl ?_
    intro j h
    simp [(mem_erase.mp h).1]
  rw [← sum_erase_add _ _ (mem_univ i),t,Function.update_self]
  linarith only [sum_erase_add univ (fun j => f (x j)) (mem_univ i)]

end FormalResearch.Discrete.Paths.Fan
