import FormalResearch.Discrete.FanDichotomyPressure

/-!
# A diagonal bound uniform down to zero density at any fixed alphabet cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x : ℝ} {N : ℕ}

def dichotomyBill (d N : ℕ) (K : ℝ) :=
  max (clusterLargePrice d (1/8)) (128*(2*max 1 ((16*K)^d*(5*(N:ℝ))^(d-1))))

theorem dichotomy_bill (ha : 1 ≤ a) (hp : 0 < P) (v : (b:ℝ)*P^(a-1) ≤ K)
    (d N : ℕ) :
    phaseBill d P (phasePrice d a b N P) ≤ max 1 ((16*K)^d*(5*(N:ℝ))^(d-1)) := by
  have s := mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 16)
  have g : 16/P*((b:ℝ)*P^a) ≤ 16*K := by
    rw [show P^a = P*P^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha]]
    exact le_trans (le_of_eq (by field_simp)) s
  apply max_le_max le_rfl
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) g d) (by positivity : 0 ≤ (5*(N:ℝ))^(d-1)))
  simp only [phasePrice,mul_pow]
  ring

theorem dichotomy_capped (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (hp : 0 < P) (v : (W.card:ℝ)*P^(U.card-1) ≤ K) (N : ℕ) :
    FiniteAt A N P (dichotomyBill J.card N K) := by
  intro V _ l p R e
  refine enlarge (phase_diagonal r hd hp e (by omega : Fintype.card V ≤ 5*N) le_rfl) ?_
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (dichotomy_bill (card_pos.mpr ⟨i,(cluster_shared r).1⟩) hp v _ _) (by norm_num)) (by norm_num))

theorem dichotomy_short (ha : 1 ≤ a) (hp : 0 < P) (nx : 1 < x)
    (pl : P ≤ 1/x) (kc : 1 ≤ K) (w : (b:ℝ) ≤ K*x^a) :
    (b:ℝ)*P^(a-1) ≤ K*x := by
  have z := (le_div_iff₀ (zero_lt_one.trans nx)).mp pl
  refine le_trans (mul_le_mul_of_nonneg_right w (pow_nonneg hp.le _)) ?_
  rw [show x^a = x*x^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha],
    ← mul_assoc K x _,mul_assoc (K*x) _ _, ← mul_pow, mul_comm x P]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) z)

end FormalResearch.Discrete.Paths.Fan
