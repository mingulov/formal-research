import FormalResearch.Discrete.FanPrimePlans

/-!
# An optimal packing for both probes

A common nonempty pin reaches at most one low group or
the two high groups. On high rows each mixed pin is
already affordable because the outside exceeds p.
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


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



theorem ratio_low (δ : Bool) (s : S ⊆ J) (x : I → Fin 4) (i : Fin 4) (h : i=0 ∨ i=1) :
    ratioCharge δ J.card i * leafCost (3/16) (ratioPlan I i) S x ≤
      ratioRows.p i * leafPrior ratioColumns S x ∧
    ratioCharge δ J.card i * leafCost (3/16) (ratioPlan I i) S x ≤
      3/16 * leafPrior ratioColumns S x := by
  have t := (common_low_charge (P:=3/16) (q:=4/9) (by norm_num) (by norm_num) (by norm_num)
    ((ratio_part i).trans (by rw [if_pos h]; norm_num)) s x).2
  have n := leaf_nonneg ratioColumns S x
  change _ * leafCost _ (ratioPlan I i) _ _ ≤ _ at t
  rcases h with rfl|rfl <;> cases δ <;> constructor <;> simp +decide [ratioRows,ratioCharge] <;>
    linarith only [n,t]

theorem ratio_high (δ : Bool) (S : Finset I) (x : I → Fin 4) (i : Fin 4) (h : ¬(i=0 ∨ i=1)) :
    ratioCharge δ J.card i * leafCost (3/16) (ratioPlan I i) S x ≤
      ratioRows.p i * leafPrior ratioColumns S x := by
  have t := direct_row (P:=3/16) (by norm_num) (H:=ratioPart i) (β:=ratioColumns)
    (by rw [ratio_part,if_neg h]; norm_num) J
  rw [ratioCharge,if_neg (mt Or.inl h),if_neg (mt Or.inr h)]
  exact mul_le_mul_of_nonneg_left (t.2 _ _) (ratioRows.nn _)

theorem ratio_pack (δ : Bool) (h : 2 ≤ J.card) :
    Prepaid ratioColumns (ratioHit δ) J (3/16) (ratioOffer δ J.card) ratioRows.p := by
  apply single_matrix (by norm_num) (ratio_batch δ J) (ratio_total _ _).symm.le
  intro S s x
  constructor
  · intro i
    by_cases t : i=0 ∨ i=1
    · exact (ratio_low δ s x i t).1
    exact ratio_high δ S x i t
  rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · have w : onSet ∅ x = fun _ => True := by ext; simp [onSet]
    simp only [leafCost,leafPrior,card_empty,pow_zero,prod_empty,mul_one,
      w,Law.mass,if_true,Law.av_const,ratio_total]
    exact mul_le_of_le_one_right (by norm_num) (ratio_offer_range δ h).2
  rw [Fin.sum_univ_four]
  by_cases a : x j=0 ∨ x j=1
  · rw [ratio_avoid (i:=2) j hj (by simp +decide [ratioPart]; tauto),
      ratio_avoid (i:=3) j hj (by simp +decide [ratioPart]; tauto),mul_zero,mul_zero,
      add_zero,add_zero]
    rcases a with a|a
    · rw [ratio_avoid (i:=1) j hj (by simp +decide [ratioPart,a]),mul_zero,add_zero]
      exact (ratio_low δ s x 0 (Or.inl rfl)).2
    rw [ratio_avoid (i:=0) j hj (by simp +decide [ratioPart,a]),mul_zero,zero_add]
    exact (ratio_low δ s x 1 (Or.inr rfl)).2
  rw [ratio_avoid (i:=0) j hj (by simp +decide [ratioPart]; tauto),
    ratio_avoid (i:=1) j hj (by simp +decide [ratioPart]; tauto),mul_zero,mul_zero]
  have u := ratio_high (J:=J) δ S x 2 (by decide)
  have v := ratio_high (J:=J) δ S x 3 (by decide)
  norm_num +decide [ratioRows] at u v
  linarith only [u,v,leaf_nonneg ratioColumns S x]
end FormalResearch.Discrete.Paths.Fan
