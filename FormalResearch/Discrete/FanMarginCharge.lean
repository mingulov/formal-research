import FormalResearch.Discrete.FanMarginSlack

/-!
# Paying all later-only pins

Complete common pins receive nothing from the escaping words.
Partial common pins have slack; all other pins exclude the
ordinary low row entirely.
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


theorem common_low_charge (hp : 0 < P) (qn : 0 < q) (ql : q ≤ 1) (b : β.mass F = P*q)
    (hs : S ⊆ J) (x : I → V) :
    P*q^J.card * leafCost P (iid I (restrictLaw β F)) S x ≤
      P*q^(J.card-S.card) * leafPrior β S x ∧
    P*q^J.card * leafCost P (iid I (restrictLaw β F)) S x ≤ P * leafPrior β S x := by
  have n : 0 < β.mass F := b.symm ▸ mul_pos hp qn
  have h := low_charge hp n (card_le_card hs) x
  rw [b,mul_div_cancel_left₀ _ hp.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hp.le
  rw [← mul_assoc,← mul_assoc] at t
  exact ⟨t,t.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hp.le (pow_le_one₀ qn.le ql)) (leaf_nonneg _ _ _))⟩

theorem pooled_escape_at {σ ρ χ : Law (I → V)} {G : V → Prop}
    (hd : 2 ≤ J.card) (hp : 0 < P) (qn : 0 < q) (ql : q ≤ 1) (an : 0 < a)
    (tn : 0 < τ) (k : a+2*τ ≤ P)
    (l : S.card < J.card → a*(1-(S.card:ℝ)/J.card)+P*q^(J.card-S.card)+2*τ ≤ P)
    (b : β.mass F = P*q)
    (v : BaseCredit β J F P σ) (y : EscapePlan β J H F P q u ρ)
    (z : EscapePlan β J G F P q u χ) (hs : S ⊆ J) (x : I → V) :
    a * leafCost P σ S x + P*q^J.card * leafCost P (iid I (restrictLaw β F)) S x +
      τ*escapeWeight J.card P q u * leafCost P ρ S x +
      τ*escapeWeight J.card P q u * leafCost P χ S x ≤ P * leafPrior β S x := by
  have j := leaf_nonneg β S x
  have y' := mul_le_mul_of_nonneg_left (y.2.1 S hs x) tn.le
  have z' := mul_le_mul_of_nonneg_left (z.2.1 S hs x) tn.le
  by_cases f : acceptsPin F S x
  · have m := v S hs x
    rw [permits,if_pos f,mul_one] at m
    have m' := mul_le_mul_of_nonneg_left m an.le
    obtain ⟨o,w⟩ := common_low_charge hp qn ql b hs x
    rcases (card_le_card hs).eq_or_lt with e|e
    · have p : (0:ℝ) < J.card := by positivity
      have g := eq_of_subset_of_card_le hs e.ge
      have yy := y.2.2 x (g ▸ f)
      have zz := z.2.2 x (g ▸ f)
      rw [← g] at yy zz
      rw [e,div_self p.ne'] at m'
      rw [yy,zz]
      linarith only [m',w]
    linarith only [m',o,y',z',mul_le_mul_of_nonneg_right (l e) j]
  have n : 0 < β.mass F := b.symm ▸ mul_pos hp qn
  have w : (iid I (restrictLaw β F)).mass (onSet S x) = 0 :=
    by_contra (fun t => f (low_matched n x t))
  have o : leafCost P (iid I (restrictLaw β F)) S x = 0 := by rw [leafCost,w,mul_zero]
  rw [o]
  linarith only [mul_le_mul_of_nonneg_left (credit_cap v hs x) an.le,y',z',
    mul_le_mul_of_nonneg_right k j]

theorem pooled_escape {σ ρ χ : Law (I → V)} {G : V → Prop}
    (hd : 2 ≤ J.card) (hp : 0 < P) (r : Room J.card P q a)
    (tn : 0 < τ) (h : MarginSpare J.card P q a τ) (b : β.mass F = P*q)
    (v : BaseCredit β J F P σ) (y : EscapePlan β J H F P q u ρ)
    (z : EscapePlan β J G F P q u χ) (hs : S ⊆ J) (x : I → V) :
    a * leafCost P σ S x + P*q^J.card * leafCost P (iid I (restrictLaw β F)) S x +
      τ*escapeWeight J.card P q u * leafCost P ρ S x +
      τ*escapeWeight J.card P q u * leafCost P χ S x ≤ P * leafPrior β S x := by
  obtain ⟨k,l⟩ := margin_spare hd hp r tn h
  exact pooled_escape_at hd hp r.1 r.2.1.le r.2.2.1 tn k (l _) b v y z hs x
end FormalResearch.Discrete.Paths.Fan
