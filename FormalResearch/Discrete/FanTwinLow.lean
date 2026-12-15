import FormalResearch.Discrete.FanTwinCredit

/-!
# The ordinary low contributions

Each accepted word is sampled from a conditional product.
An incompatible pin consumes none of the later-only budget.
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


theorem twin_low_cost (hk : S.card ≤ d) (hp : 0 < P) (qn : 0 < q) (ql : q < 1)
    (h : β.mass F = P*q) (x : I → V) :
    let l := P/2*q^d
    let u := iid I (restrictLaw β F)
    l * leafCost P u S x ≤ P/2*leafPrior β S x ∧
    l * leafCost P u S x ≤ P/2*q^(d-S.card)*permits F S x*leafPrior β S x := by
  intro l u
  have v : 0 < β.mass F := h.symm ▸ mul_pos hp qn
  have t := low_charge hp v hk x
  rw [h,mul_div_cancel_left₀ _ hp.ne'] at t
  have k : l * leafCost P u S x ≤ P/2*q^(d-S.card)*leafPrior β S x := by
    unfold l
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  refine ⟨k.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ qn.le ql.le)) (leaf_nonneg _ _ _)),?_⟩
  unfold permits
  split
  · rw [mul_one]
    exact k
  next b =>
    have e : u.mass (onSet S x) = 0 := by
      by_contra f
      exact b (low_matched v x f)
    simp [leafCost,e]

def lowFour (_J : Finset I) (β : Law (Fin 4)) : Fin 4 → Law (I → Fin 4) :=
  ![iid I β,iid I (restrictLaw β sideA),iid I (restrictLaw β sideB),iid I (fixedLetter 1)]

def payouts (d : ℕ) (P q a : ℝ) (β : Law (Fin 4)) :=
  quadWeights 0 (P/2*q^d) (P/2*q^d) (extraWeight d P q a β 1)

theorem low_four_good (hp : 0 < P) (g : Room J.card P q a)
    (s : η₄.mass sideA = P*q) (t : η₄.mass sideB = P*q) :
    GoodBatch J crossed (payouts J.card P q a η₄) (lowFour J η₄) := by
  have n := g.1
  have p := mul_pos hp n
  intro i
  constructor
  · exact quad_nonneg le_rfl (by positivity : 0 ≤ P/2*q^J.card) (by positivity)
      (mul_nonneg (spare_pos hp g).le (pow_nonneg (η₄.nn _) _)) i
  intro h
  fin_cases i
  · exact False.elim (lt_irrefl _ h)
  · intro x hx j _
    change 0 < (iid I (restrictLaw η₄ sideA)).p x at hx
    exact Or.inr (((restrict_pos (s.trans_gt p) _).mp (block_support hx j)).2)
  · intro x hx j _
    change 0 < (iid I (restrictLaw η₄ sideB)).p x at hx
    exact Or.inr (((restrict_pos (t.trans_gt p) _).mp (block_support hx j)).2)
  · exact fixed_word_good (x₀:=1) (show crossed 3 1 by unfold crossed sideA sideB; decide) J
end FormalResearch.Discrete.Paths.Fan
