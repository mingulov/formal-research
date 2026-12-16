import FormalResearch.Discrete.FanTestAward

/-!
# Exact retained mass and the full common charge

Both identities are consequences of the same pointwise
sum. Later-only common pins use the whole contribution
of the core and its top-up.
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

theorem award_total (h : AwardValue J α₁ F E₀ A₀ P) (β : Law V) (G : V → V → Prop) :
    ∑ i, α₁.p i * awardShare J β P G F E₀ A₀ i =
      outsideBill α₁ β G F E₀ P J.card + P*(β.mass F/P)^J.card := by
  rw [div_pow,← mul_div_assoc,← accepts_iid,← award_weighted h (Y:=acceptsPin F J)
      (fun _ n => n),sum_div,outsideBill,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold awardShare
  by_cases z : E₀ i
  · simp [z]
  simp only [if_neg z,award_split]
  unfold retainSlab
  ring

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem on_common {x y : I → V} (a : acceptsPin F J x) (t : onSet J x y) :
    acceptsPin F J y := fun i h => (t i h).symm ▸ a i h

theorem full_slab (hp : 0 < P) (β : Law V) (x : I → V)
    (B : (I → V) → Prop) (J : Finset I) :
    retainSlab β J P B * leafCost P (restrictLaw (iid I β) B) J x =
    (iid I β).mass (fun y => B y ∧ onSet J x y) := by
  unfold retainSlab leafCost
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos hp _).ne',mass_restricted]

theorem award_full (h : AwardValue J α₁ F E₀ A₀ P) (hp : 0 < P) (β : Law V)
    (G : V → V → Prop) (x : I → V) (a : acceptsPin F J x)
    (z : ∀ i, E₀ i → leafCost P (X₀ i) J x = 0) :
    ∑ i, α₁.p i * awardShare J β P G F E₀ A₀ i *
      leafCost P (awardPlan J β G F E₀ A₀ X₀ i) J x = P * leafPrior β J x := by
  have t : leafPrior β J x = (iid I β).mass (onSet J x) :=
    (onSet_prob (fun _ => β) _ _).symm
  rw [t,← award_weighted h (fun _ v => on_common a v)]
  apply sum_congr rfl
  intro i _
  by_cases n : E₀ i
  · simp [awardShare,awardPlan,n,z i n]
  simp only [awardShare,awardPlan,if_neg n,mul_assoc,full_slab hp]
  congr 2
  funext y
  by_cases u : onSet J x y
  · simp [awardSet,u,on_common a u]
  simp [u]
end FormalResearch.Discrete.Paths.Fan
