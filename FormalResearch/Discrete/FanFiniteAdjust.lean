import FormalResearch.Discrete.FanFiniteTest

/-!
# Adjusting the low degree after sampling a matrix
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ε : ℝ}

theorem finite_adjust (hp : 0 < P) (pl : P ≤ 1) (hh : h ≤ 1)
    (o : P+h-1 = δ*P) (e : 0 < ε)
    (d : P*(1+ε) ≤ D) (l : D ≤ 1) (n : 0 ≤ β) (b : β ≤ 1/2) (z : 2*β ≤ δ*P) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧ 1 ≤ L+h ∧ (1-β)*L+β*D = P ∧
      (L+h-1)/P ≤ δ ∧ L/P ≤ 1-β*ε := by
  have s : 0 < 1-β := by linarith
  let f := β*(D-P)/(1-β)
  have w : f ≤ 2*β := by
    unfold f
    rw [div_le_iff₀ s]
    linarith only [mul_le_mul_of_nonneg_left l n,mul_nonneg n hp.le,
      mul_le_mul_of_nonneg_left b n]
  have t : β*ε*P ≤ f := by
    unfold f
    rw [le_div_iff₀ s]
    linarith only [mul_le_mul_of_nonneg_left d n,
      mul_nonneg (show 0 ≤ β*ε*P by positivity) n]
  have k : 0 ≤ f := (by positivity : 0 ≤ β*ε*P).trans t
  refine ⟨P-f,by linarith only [o,w,z,hh],by linarith only [k,pl],
    by linarith only [o,w,z],?_,?_,?_⟩
  · have a : f*(1-β) = β*(D-P) := div_mul_cancel₀ _ s.ne'
    linarith only [a]
  · rw [div_le_iff₀ hp]
    linarith only [o,k]
  rw [div_le_iff₀ hp]
  linarith only [t]

theorem finite_low_price (hp : 0 < P)
    (z : 0 ≤ L) (w : L/P ≤ 1-β*ε) (n : 0 ≤ β) (e : 0 < ε)
    (u : 4*C ≤ (b:ℝ)*(β*ε)) : C*(L/P)^b ≤ 1/4 := by
  have k := div_nonneg z hp.le
  have v := overlap_decay (mul_nonneg n e.le) (k.trans w) b
  have g := mul_le_mul u (pow_le_pow_left₀ k w b)
    (pow_nonneg k _) (by positivity : 0 ≤ (b:ℝ)*(β*ε))
  linarith only [g,v,pow_nonneg (k.trans w) b]

end FormalResearch.Discrete.Paths.Fan
