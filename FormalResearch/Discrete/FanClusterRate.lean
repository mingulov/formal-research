import FormalResearch.Discrete.FanClusterShortPay

/-!
# The last-column price is controlled exactly at the scalar threshold
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x η : ℝ}

def clusterMaxFee (d : ℕ) (x K : ℝ) := max 2 ((32*K*x^d)^d)

theorem cluster_last (da : d ≤ a) (hp : 0 < P) (nh : 0 ≤ h) (lh : h ≤ 1)
    (nx : 1 < x) (z : P*h^(d-1)*x^d ≤ 1) :
    P^a*(h^a)^(d-1)*(x^a)^d ≤ P^d*(x^d)^d := by
  have v : 0 < x := by linarith
  have e : P^a*(h^a)^(d-1)*(x^a)^d = (P*h^(d-1)*x^d)^a := by
    simp only [mul_pow,← pow_mul,mul_comm]
  rw [e,show a = (a-d)+d by omega,pow_add]
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) z)).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hp.le (pow_le_one₀ nh lh)) _

theorem cluster_last_fee (hd : 2 ≤ d) (da : d ≤ a) (hp : 0 < P) (nh : 0 ≤ h) (lh : h ≤ 1)
    (nx : 1 < x) (z : P*h^(d-1)*x^d ≤ 1) (kc : 1 ≤ K)
    (nb : 0 < β) (g : P/(16*b) ≤ β) (vb : 1 ≤ b) (bnd : (b:ℝ) ≤ K*x^a) :
    (h^a*(2/β))^(d-1)*(P^a*(2/β)) ≤ (32*K*x^d)^d := by
  have n : 0 < K := by linarith
  have w : 0 < x := by linarith
  have l : 2/β ≤ 32*K*x^a/P := by
    rw [div_le_div_iff₀ nb hp]
    have c := (div_le_iff₀ (by positivity)).mp g
    linarith only [c,mul_le_mul_of_nonneg_right bnd nb.le]
  calc
    _ = (P^a*(h^a)^(d-1))*(2/β)^d := by
      rw [mul_pow,show (2/β)^d = (2/β)^(d-1)*(2/β) by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l d)
        (show 0 ≤ P^a*(h^a)^(d-1) by positivity)
    _ ≤ _ := by
      rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp _),mul_pow (32*K),mul_pow (32*K)]
      linarith only [mul_le_mul_of_nonneg_left (cluster_last da hp nh lh nx z)
        (pow_nonneg (show 0 ≤ 32*K by positivity) d)]

end FormalResearch.Discrete.Paths.Fan
