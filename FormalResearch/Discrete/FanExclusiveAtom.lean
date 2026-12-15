import FormalResearch.Discrete.FanShapeSlack

/-!
# Charging a single additional low atom

Use an atom small enough even for the full later cylinder.
No positive minimum over all prior letters is required.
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


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


def extraWeight (d : ℕ) (P q a : ℝ) (β : Law V) (v : V) :=
  spare d P q a * β.p v^d

theorem fixed_word_good {x₀ : V} (g : F x₀) (J : Finset I) :
    GoodRow J F (iid I (fixedLetter x₀)) := by
  intro y h i _
  have t := block_support h i
  have e : y i = x₀ := by by_contra v; simp [fixedLetter,v] at t
  rwa [e]

theorem fixed_word_bound (_hd : 2 ≤ d) (hk : S.card ≤ d) (hp : 0 < P) (pl : P < 1)
    (g : Room d P q a) (β : Law V) (v : V) (x : I → V) :
    extraWeight d P q a β v * leafCost P (iid I (fixedLetter v)) S x ≤
      spare d P q a * leafPrior β S x := by
  have n := spare_pos hp g
  obtain ⟨l,t⟩ := fixed_word_cost hp pl v S x
  by_cases k : acceptsPin (fun i => i = v) S x
  · have m : leafPrior β S x = β.p v^S.card := by
      rw [leafPrior,← prod_const]
      exact prod_congr rfl fun i hi => congrArg β.p (k i hi)
    have j : β.p v ≤ 1 := by rw [← Law.mass_single]; exact Law.mass_one _ _
    rw [m]
    exact (mul_le_of_le_one_right (mul_nonneg n.le (pow_nonneg (β.nn _) _)) l).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (β.nn _) j hk) n.le)
  rw [t k,mul_zero]
  exact mul_nonneg n.le (leaf_nonneg _ _ _)

theorem reserved_charge (hd : 2 ≤ d) (hk : S.card ≤ d) (hp : 0 < P) (pl : P < 1)
    (g : Room d P q a) (bn : 0 ≤ b) (bl : b ≤ 1)
    (β : Law V) (v : V) (x : I → V)
    (miss : acceptsPin (fun i => i = v) S x → S.card = 0 ∨ b ≤ 1/2) :
    twoCharge d S.card P q a b * leafPrior β S x +
      extraWeight d P q a β v * leafCost P (iid I (fixedLetter v)) S x ≤ P * leafPrior β S x := by
  obtain ⟨f,w⟩ := two_charge hd hk hp g bn bl
  by_cases t : acceptsPin (fun i => i = v) S x
  · refine (add_le_add le_rfl (fixed_word_bound hd hk hp pl g β v x)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (w (miss t)) (leaf_nonneg _ _ _)
  rw [(fixed_word_cost hp pl v S x).2 t,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right f (leaf_nonneg _ _ _)
end FormalResearch.Discrete.Paths.Fan
