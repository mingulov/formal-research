import FormalResearch.Discrete.FanRedraw

/-!
# Mixing the high-row plans

Choose a low row with a fixed distribution θ. Each compatible
low row then provides a linear credit on a high-row pin.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


def averagedLaw (θ : Law V) (σ : V → Law (I → V)) : Law (I → V) where
  p x := θ.av fun i => (σ i).p x
  nn x := sum_nonneg fun i _ => mul_nonneg (θ.nn i) ((σ i).nn x)
  total := by
    rw [← av_sum θ univ (fun i x => (σ i).p x)]
    simp only [Law.total,Law.av_const]

theorem averaged_cost (θ : Law V) (σ : V → Law (I → V)) (P : ℝ) (S : Finset I)
    (x : I → V) :
    leafCost P (averagedLaw θ σ) S x = θ.av fun i => leafCost P (σ i) S x := by
  simp only [leafCost,Law.av_scale]
  congr 1
  unfold Law.mass Law.av
  simp only [averagedLaw,Law.av,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem averaged_good (g : ∀ i, 0 < θ.p i → GoodRow J H (σ i)) :
    GoodRow J H (averagedLaw θ σ) := by
  intro x hx j hj
  by_contra v
  have t : θ.av (fun i => (σ i).p x) = θ.av (fun _ => 0) := by
    apply Law.av_congr
    intro i hi
    exact ((σ i).nn _).eq_or_lt.resolve_right (fun k => v (g i hi x k j hj)) |>.symm
  rw [Law.av_const] at t
  exact hx.ne' t

def compatible (θ : Law V) (G : V → V → Prop) (S : Finset I) (x : I → V) :=
  θ.mass fun i => acceptsPin (G i) S x

theorem pooled_credit (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (bl : ∀ i, 0 < θ.p i → β.mass (G i) < P) (cp : P ≤ β.mass H) :
    ∃ u : Law (I → V), GoodRow J H u ∧ ∀ S ⊆ J, ∀ x,
      leafCost P u S x ≤ leafPrior β S x *
        (1 - (S.card:ℝ)/J.card * redrawRate J.card P (β.mass H) * compatible θ G S x) := by
  have t (i : V) : ∃ u : Law (I → V), 0 < θ.p i → GoodRow J H u ∧
      ∀ S ⊆ J, ∀ x, leafCost P u S x ≤ leafPrior β S x *
        (1 - (S.card:ℝ)/J.card * redrawRate J.card P (β.mass H) *
          (if acceptsPin (G i) S x then 1 else 0)) := by
    by_cases v : 0 < θ.p i
    · obtain ⟨u,h⟩ := credit_row hd hp pl (bl i v) cp
      exact ⟨u,fun _ => h⟩
    exact ⟨iid I β,fun h => False.elim (v h)⟩
  choose σ hs using t
  refine ⟨_,averaged_good (σ:=σ) (θ:=θ) (fun i hi => (hs i hi).1),?_⟩
  intro S g x
  have z := av_support_le θ (fun i hi => (hs i hi).2 S g x)
  simp only [Law.av_scale,Law.av_sub,Law.av_const] at z
  rw [averaged_cost]
  exact z
end FormalResearch.Discrete.Paths.Fan
