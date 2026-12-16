import FormalResearch.Discrete.FanCredit

/-!
# Normalizing one matrix of row payouts

Store both contributions in units multiplied by P. This lets
the marginal condition and each row condition be checked separately.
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


def GoodBatch (J : Finset I) (G : V → V → Prop) (h : V → ℝ)
    (σ : V → Law (I → V)) :=
  ∀ i, 0 ≤ h i ∧ (0 < h i → GoodRow J (G i) (σ i))

theorem matrix_prepaid (hp : 0 < P) (hs : GoodBatch J G h σ) (ls : GoodBatch J G l ρ)
    (wt : P*W ≤ ∑ i, h i + ∑ i, l i)
    (k : ∀ S ⊆ J, ∀ x, (∀ i,
      h i*leafCost P (σ i) S x + l i*leafCost P (ρ i) S x ≤ w.p i*leafPrior β S x) ∧
      ∑ i, (h i*leafCost P (σ i) S x + l i*leafCost P (ρ i) S x) ≤ P*leafPrior β S x) :
    Prepaid β G J P W w.p := by
  let m (i : V) (x : I → V) := (h i * (σ i).p x + l i * (ρ i).p x)/P
  refine ⟨m,fun i x => div_nonneg (add_nonneg (mul_nonneg (hs i).1 ((σ i).nn x))
    (mul_nonneg (ls i).1 ((ρ i).nn x))) hp.le,?_,?_,?_⟩
  · intro i x hx
    have t : 0 < h i * (σ i).p x + l i * (ρ i).p x := (div_pos_iff_of_pos_right hp).mp hx
    rcases lt_or_ge 0 (h i * (σ i).p x) with z|z
    · exact (hs i).2 (pos_of_mul_pos_left z ((σ i).nn _)) x (pos_of_mul_pos_right z (hs i).1)
    have z' : 0 < l i * (ρ i).p x := by linarith
    exact (ls i).2 (pos_of_mul_pos_left z' ((ρ i).nn _)) x (pos_of_mul_pos_right z' (ls i).1)
  · simp only [m,← sum_div,sum_add_distrib,← mul_sum,Law.total,mul_one,← sum_mul,one_mul]
    rw [le_div_iff₀ hp,mul_comm]
    exact wt
  intro S g x
  have e (i) : P*(P^S.card * rawPin (m i) S x) =
      h i*leafCost P (σ i) S x + l i*leafCost P (ρ i) S x := by
    simp only [m,rawPin,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,mul_assoc,
      ← mul_sum,leafCost,Law.mass,Law.av]
    rw [mul_left_comm P,mul_div_cancel₀ _ hp.ne']
    ring
  obtain ⟨mix,late⟩ := k S g x
  constructor
  · rw [Law.total,one_mul,← mul_le_mul_iff_right₀ hp,mul_sum,mul_sum]
    simp only [e]
    exact late
  · intro i
    rw [pow_succ',mul_assoc,e]
    exact mix i
end FormalResearch.Discrete.Paths.Fan
