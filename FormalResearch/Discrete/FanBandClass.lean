import FormalResearch.Discrete.FanBandTest

/-!
# The uniform comparison for disjoint rectangles
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}

theorem sheet_groups (A : Pattern 2 I E) (S : Finset (Finset I)) :
    (S : Set (Finset I)).PairwiseDisjoint (rowGroup A) := by
  intro U _ V _ n
  apply disjoint_left.mpr
  intro j a b
  exact n (((rowGroup_eq _ _ _).mp a).symm.trans ((rowGroup_eq _ _ _).mp b))

theorem band_parallel (g : parallelRows A) (h : Universal A C)
    {S : Finset (Finset I)} (s : S ⊆ sheetSets A)
    (x : ∀ U ∈ S, ∀ V ∈ S, sheetSize U < 2*sheetSize V) :
    bandPenalty 1 ^ S.card ≤ C := by
  rcases S.eq_empty_or_nonempty with e|e
  · rw [e,card_empty,pow_zero]
    exact at_least_one (at_density h zero_lt_one) zero_lt_one le_rfl
  obtain ⟨V,hv,t⟩ := exists_min_image S card e
  have y (U) (u : U ∈ S) : U ∈ sheetAll A := (mem_filter.mp (s u)).1
  have v := card_pos.mpr (mem_filter.mp (y V hv)).2.1
  have f : BandPackets A S id (rowGroup A) V.card 1 := by
    constructor
    · intro U hu j hj
      rw [(rowGroup_eq _ _ _).mp hj]
      have a : U.card < 2*V.card := by
        exact_mod_cast (show (U.card:ℝ) < 2*V.card from x U hu V hv)
      exact ⟨Subset.refl _,a.le⟩
    · intro T m
      have d : (T : Set (Finset I)).PairwiseDisjoint id := by
        intro i hi j hj a
        exact sheet_disjoint g (y _ (m hi)) (y _ (m hj)) a
      rw [one_mul,card_biUnion d]
      exact (show V.card*T.card = ∑ _i ∈ T, V.card by simp [Nat.mul_comm]).trans_le
        (sum_le_sum fun i hi => t i (m hi))
    · intro T m
      rw [card_biUnion (sheet_groups _ _)]
      exact (show 2*T.card = ∑ _i ∈ T, 2 by simp [Nat.mul_comm]).trans_le
        (sum_le_sum fun _ hi => (mem_filter.mp (s (m hi))).2)
  exact band_lower f v one_pos h

theorem band_iff {F : Family} (D : ℕ)
    (g : ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E), F A → parallelRows A)
    (b : ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      F A → ∀ i, (children A i).card ≤ D) :
    UniformFamily F ↔
      ∃ B : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
        F A → bandLimit (sheetSets A) sheetSize B := by
  constructor
  · rintro ⟨K,u⟩
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt K (band_penalty_gt (D:=1) one_pos)
    refine ⟨n,?_⟩
    intro I E _ _ A a S s x
    by_contra! z
    exact h.not_ge ((pow_le_pow_right₀ (band_penalty_gt one_pos).le z.le).trans
      (band_parallel (g A a) (u A a) s x))
  rintro ⟨B,l⟩
  exact ⟨exp (8*D*B),fun A a => band_upper (g A a) (b A a) (l A a)⟩

end FormalResearch.Discrete.Paths.Fan
