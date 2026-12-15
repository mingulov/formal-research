import FormalResearch.Discrete.FanTestRates

/-!
# All later pins on the tagged fork

Two scalar inequalities suffice because the total of all
auxiliary and tagged weights is at most 1/1000. Their mixed charges
already bound their contribution on every pin.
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



variable [DecidableEq X] {Ω Λ : Finset X} {ξ₀ : Law (X → TestLetter I)}
variable {pick : (X → TestLetter I) → TestLetter I}
variable {extra : TestLetter I → Law (X → TestLetter I)}

theorem tally_upper {g : TestLetter I → ℝ} {M : ℝ} (z : 0 ≤ M) (t : ∀ i, g i ≤ M) :
    tokenSize I * testTally g ≤ 1/1000 * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (token_bounds I).2.2 z)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (token_bounds I).1.le
  unfold testCount testTally
  rw [add_mul,add_mul,Finset.sum_mul]
  simp only [one_mul]
  exact add_le_add (add_le_add (t _) (t _)) (sum_le_sum fun _ _ => t _)

theorem tag_pool (h : a₁ ≠ a₂) (w : Ω.card = 2)
    (d : tagPicks a₁ a₂ Ω pick) (z : tagExtra a₁ a₂ Ω extra)
    (s : Λ ⊆ Ω) (v : Λ.Nonempty) (x : X → TestLetter I)
    (n : ¬(Λ = Ω ∧ acceptsPin (inCommon a₁ a₂) Λ x)) :
    ∑ i, (tagEarlier h).p i * tagRate a₁ a₂ Ω pick extra Λ x i ≤
      1/3*leafPrior (tagLater a₁ a₂) Λ x := by
  have t := tag_rate_cap h d z s x
  have r := tally_upper (leaf_nonneg _ _ _) t
  rw [tag_sum h,tag_rate_zero d Λ x (Or.inl rfl),tag_rate_zero d Λ x (Or.inr rfl),
    mul_zero,mul_zero,add_zero,add_zero]
  have u := leaf_nonneg (tagLater a₁ a₂) Λ x
  have a : 0 ≤ tagHigh a₁ a₂ := le_trans (by norm_num) (high_bounds h).1
  have b : 0 ≤ tagCore I := le_trans (by norm_num) (core_bounds I).1
  by_cases q : acceptsPin (inCommon a₁ a₂) Λ x
  · have l : Λ.card = 1 := by
      have g := card_pos.mpr v
      have f := card_lt_card (show Λ ⊂ Ω from Finset.ssubset_iff_subset_ne.mpr
        ⟨s,fun y => n ⟨y,q⟩⟩)
      omega
    obtain ⟨t₀,t₁⟩ := tag_rates_half h w d z s l x q
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t₀ a)
      (mul_le_mul_of_nonneg_left t₁ b)) r) ?_
    linarith only [mul_le_mul_of_nonneg_right (high_bounds h).2 u,
      mul_le_mul_of_nonneg_right (core_bounds I).2.le u,u]
  rw [tag_core_miss d s x q,mul_zero,add_zero]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (t _) a) r) ?_
  linarith only [mul_le_mul_of_nonneg_right (high_bounds h).2 u,u]

theorem tag_prepaid (h : a₁ ≠ a₂) (l : 2 < Fintype.card I)
    (e : Even (Fintype.card I)) (w : Ω.card = 2) :
    Prepaid (tagLater a₁ a₂) (twoTable a₁ a₂ 1) Ω (1/3) 1 (tagEarlier h).p := by
  obtain ⟨pick,d⟩ := tag_picks h e w
  obtain ⟨T,z⟩ := tag_credit h w
  refine award_prepaid (by norm_num) (tag_valid d) (tag_value h d)
    z.2.1 (test_size h 1) z.2.2.1 z.2.2.2 ?_ (fun _ s => tag_pool h w d z s)
  rw [w,test_bill h l,later_common h]
  norm_num
end FormalResearch.Discrete.Paths.Fan
