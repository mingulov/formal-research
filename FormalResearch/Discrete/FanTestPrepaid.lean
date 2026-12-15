import FormalResearch.Discrete.FanTestMixed

/-!
# Reducing the proof to proper and outside pins

Exempt rows supply zero full common charge. The zero pin
is the total budget, leaving only nonempty partial or outside
words for a nontrivial estimate.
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

def awardRate (J : Finset I) (β : Law V) (P : ℝ)
    (G : V → V → Prop) (F E : V → Prop) (A : V → (I → V) → Prop)
    (X : V → Law (I → V)) (S : Finset I) (x : I → V) (i : V) :=
  awardShare J β P G F E A i * leafCost P (awardPlan J β G F E A X i) S x

theorem award_prepaid
    (hp : 0 < P) (v : AwardValid J G₀ F E₀ A₀) (h : AwardValue J α₁ F E₀ A₀ P)
    (z : ∀ i, E₀ i → GoodRow J (G₀ i) (X₀ i))
    (b : ∀ i, ¬E₀ i → β.mass (G₀ i) ≤ P)
    (c : ∀ i, E₀ i → ∀ S ⊆ J, ∀ x, leafCost P (X₀ i) S x ≤ leafPrior β S x)
    (r : ∀ i, E₀ i → ∀ x, acceptsPin F J x → leafCost P (X₀ i) J x = 0)
    (e : outsideBill α₁ β G₀ F E₀ P J.card + P*(β.mass F/P)^J.card = P)
    (d : ∀ S ⊆ J, S.Nonempty → ∀ x, ¬(S = J ∧ acceptsPin F S x) →
      ∑ i, α₁.p i * awardRate J β P G₀ F E₀ A₀ X₀ S x i ≤ P*leafPrior β S x) :
    Prepaid β G₀ J P 1 α₁.p := by
  have t := (award_total h β G₀).trans e
  apply single_matrix hp (award_batch hp v α₁ β z) (by rw [mul_one,t])
  intro S s x
  constructor
  · intro i
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (award_cap hp v b s x (fun j u => c j u _ s x) i) (α₁.nn i)
  rcases S.eq_empty_or_nonempty with rfl|u
  · simp only [leafCost,leafPrior,card_empty,pow_zero,prod_empty,one_mul,mul_one]
    have w : onSet ∅ x = fun _ => True := by ext; simp [onSet]
    simp only [w,Law.mass,if_true,Law.av_const,mul_one,t,le_refl]
  by_cases a : S = J ∧ acceptsPin F S x
  · obtain ⟨rfl,a⟩ := a
    exact (award_full h hp β G₀ x a fun i n => r i n _ a).le
  simpa only [awardRate,mul_assoc] using d S s u x a

theorem award_ignored (n : ¬ E₀ v₁) (q : ∀ x, ¬ awardSet J G₀ F A₀ v₁ x)
    (S : Finset I) (x : I → V) :
    awardRate J β P G₀ F E₀ A₀ X₀ S x v₁ = 0 := by
  simp [awardRate,awardShare,n,retainSlab,Law.mass_empty _ q]
end FormalResearch.Discrete.Paths.Fan
