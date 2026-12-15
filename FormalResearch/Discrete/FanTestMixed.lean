import FormalResearch.Discrete.FanTestCommonPrice

/-!
# All mixed pins for an awarded sampler

Each ordinary row pays with unused-degree slack. Exempt
rows provide their own law and cost bound. This includes
zero-mass rows without conditioning on a positive event.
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


variable {F₀ : V → Prop} {G₀ : V → V → Prop} {v₁ v₂ : V} {α₁ β₁ : Law V} {w₁ : I → V}



variable {E₀ : V → Prop} {A₀ : V → (I → V) → Prop} {X₀ : V → Law (I → V)}

theorem award_nn (hp : 0 < P) (β : Law V) (J : Finset I) (G : V → V → Prop)
    (F E : V → Prop) (A : V → (I → V) → Prop) (i : V) :
    0 ≤ awardShare J β P G F E A i := by
  unfold awardShare
  split
  · exact zero_le_one
  exact div_nonneg (Law.mass_nonneg _ _) (pow_nonneg hp.le _)

theorem award_batch (hp : 0 < P) (v : AwardValid J G₀ F E₀ A₀) (α β : Law V)
    (z : ∀ i, E₀ i → GoodRow J (G₀ i) (X₀ i)) :
    GoodBatch J G₀ (fun i => α.p i * awardShare J β P G₀ F E₀ A₀ i)
      (awardPlan J β G₀ F E₀ A₀ X₀) := by
  intro i
  refine ⟨mul_nonneg (α.nn i) (award_nn hp _ _ _ _ _ _ _),?_⟩
  intro h
  by_cases n : E₀ i
  · simpa only [awardPlan,if_pos n] using z i n
  have b : 0 < (iid I β).mass (awardSet J G₀ F A₀ i) := by
    have u := pos_of_mul_pos_right h (α.nn i)
    simp only [awardShare,if_neg n,retainSlab] at u
    simpa using (lt_div_iff₀ (pow_pos hp _)).mp u
  rw [awardPlan,if_neg n]
  intro y f
  exact award_valid v n y ((restrict_pos b y).mp f).2

theorem award_charge (hp : 0 < P) (v : AwardValid J G₀ F E₀ A₀)
    (n : ¬ E₀ v₁) (s : S ⊆ J) (x : I → V) :
    awardShare J β P G₀ F E₀ A₀ v₁ * leafCost P (awardPlan J β G₀ F E₀ A₀ X₀ v₁) S x ≤
    (β.mass (G₀ v₁)/P) ^ (J.card-S.card) * leafPrior β S x := by
  rw [awardShare,awardPlan,if_neg n,if_neg n]
  exact slab_charge hp _ _ s _ (award_valid v n)

theorem award_cap (hp : 0 < P) (v : AwardValid J G₀ F E₀ A₀)
    (b : ∀ i, ¬E₀ i → β.mass (G₀ i) ≤ P) (s : S ⊆ J) (x : I → V)
    (c : ∀ i, E₀ i → leafCost P (X₀ i) S x ≤ leafPrior β S x) (i : V) :
    awardShare J β P G₀ F E₀ A₀ i * leafCost P (awardPlan J β G₀ F E₀ A₀ X₀ i) S x ≤
      leafPrior β S x := by
  by_cases n : E₀ i
  · simpa only [awardShare,awardPlan,if_pos n,one_mul] using c i n
  exact (award_charge hp v n s x).trans (mul_le_of_le_one_left (leaf_nonneg _ _ _)
    (pow_le_one₀ (div_nonneg (β.mass_nonneg _) hp.le) ((div_le_one hp).mpr (b i n))))

theorem slab_miss (v : AwardValid J G₀ F E₀ A₀)
    (n : ¬E₀ v₁) (s : S ⊆ J) (x : I → V) (j : ¬acceptsPin (G₀ v₁) S x) :
    awardShare J β P G₀ F E₀ A₀ v₁ * leafCost P (awardPlan J β G₀ F E₀ A₀ X₀ v₁) S x = 0 := by
  rw [awardShare,awardPlan,if_neg n,if_neg n,retainSlab,leafCost]
  rw [div_mul_eq_mul_div,mul_left_comm,mass_restricted]
  have z : (iid I β).mass (fun y => awardSet J G₀ F A₀ v₁ y ∧ onSet S x y) = 0 := by
    apply Law.mass_empty
    intro y f
    apply j
    intro i u
    rw [← f.2 _ u]
    exact award_valid v n y f.1 i (s u)
  rw [z,mul_zero,zero_div]
end FormalResearch.Discrete.Paths.Fan
