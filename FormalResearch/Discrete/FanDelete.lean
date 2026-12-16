import FormalResearch.Discrete.FanBlock

/-!
# Deleting the constraints charged to a scope

Discard edges meeting the observed sites. The remaining event is
independent of the pin, and each deleted edge costs one density factor.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def keep (U : I → Finset I) (T : Scope 2 I) (j : I) :=
  if j ∈ T 0 then ∅ else U j \ T 1

omit [Fintype I] in
theorem keep_sub (U : I → Finset I) (T : Scope 2 I) (j : I) : keep U T j ⊆ U j := by
  unfold keep
  split
  · exact empty_subset _
  · exact sdiff_subset

theorem keep_split {U : I → Finset I} (d : Split U) (T : Scope 2 I) :
    Split (keep U T) := by
  intro i hi j hj ne
  exact Disjoint.mono (keep_sub _ _ _) (keep_sub _ _ _) (d hi hj ne)

omit [Fintype I] [Fintype V] in
theorem keep_free (U : I → Finset I) (T : Scope 2 I) (R : (Fin 2 → V) → Prop)
    (x y : Assignment 2 I V) : scan (keep U T) R (cut T x y) ↔ scan (keep U T) R x := by
  have g (i j : I) (h : i ∈ keep U T j) :
      sides (cut T x y 1 i) (cut T x y 0 j) = sides (x 1 i) (x 0 j) := by
    unfold keep at h
    split at h
    · simp at h
    · rename_i h₀
      simp [cut,h₀,(mem_sdiff.mp h).2]
  exact ⟨fun h i j hi => (g i j hi) ▸ h i j hi,fun h i j hi => (g i j hi).symm ▸ h i j hi⟩

theorem scan_gap {U : I → Finset I} (d : Split U) (T : Scope 2 I)
    (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    Paths.density p R ^ (∑ j, ((U j).card - (keep U T j).card)) *
        (Paths.prior p).mass (scan (keep U T) R) ≤
      (Paths.prior p).mass (scan U R) := by
  rw [scan_mass d,scan_mass (keep_split d T),← prod_pow_eq_pow_sum,← prod_mul_distrib]
  have c (x : V) : 0 ≤ column p R x := Law.mass_nonneg _ _
  apply Finset.prod_le_prod
  · intro j _
    exact mul_nonneg (pow_nonneg (Law.mass_nonneg _ _) _) (av_nn _ fun x => pow_nonneg (c x) _)
  intro j _
  rw [← column_mean]
  refine (moment_gap (p 0) c _ _).trans_eq ?_
  rw [Nat.add_sub_of_le (card_le_card (keep_sub _ _ _))]

variable {A : Pattern 2 I E}

omit [DecidableEq I] in
theorem split_parents (h : WithoutFork A) : Split (parents A) :=
  fun _ _ _ _ ne => row_disjoint h ne

omit [DecidableEq I] [Fintype V] in
theorem scan_parents (A : Pattern 2 I E) (R : (Fin 2 → V) → Prop) :
    scan (parents A) R = fits A R := by
  funext z
  apply propext
  constructor
  · intro h e
    have g : (fun j => z j (A j e)) = sides (z 1 (A 1 e)) (z 0 (A 0 e)) := by
      funext j
      fin_cases j <;> rfl
    rw [g]
    exact h _ _ (mem_row.mpr ⟨e,rfl,rfl⟩)
  · intro h i j v
    obtain ⟨e,rfl,rfl⟩ := mem_row.mp v
    have g : sides (z 1 (A 1 e)) (z 0 (A 0 e)) = (fun j => z j (A j e)) := by
      funext j
      fin_cases j <;> rfl
    rw [g]
    exact h e

end FormalResearch.Discrete.Paths.Fan
