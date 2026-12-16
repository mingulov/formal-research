import FormalResearch.Discrete.FanPhaseDiagonal

/-!
# Convert the truncated exponential branch back to a width bound
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x : ℝ}

theorem phase_base (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (od : PhaseOdds P t) :
    ∃ x : ℝ, 1 < x ∧ x^d*(P^d*t^(d-1)) = 1 ∧ x^d*(P*(1-P)^(d-1)) < 1 := by
  obtain ⟨ht,u,v⟩ := od
  have a := show 1 ≤ d by omega
  have p : 0 < P^d*t^(d-1) := by positivity
  obtain ⟨q,_,n,l,e,_⟩ := overlap_root a p (finite_bound_lt a ht hp pl v)
  have b : P*(1-P)^(d-1) < P^d*t^(d-1) := by
    have w := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ u (sub_nonneg.mpr pl.le) (by omega : d-1 ≠ 0)) hp
    rw [mul_comm t P,mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel a] at w
    exact w
  refine ⟨q⁻¹,(one_lt_inv₀ n).mpr l,?_,?_⟩
  · rw [inv_pow,e,inv_mul_cancel₀ p.ne']
  rw [inv_pow,e,inv_mul_lt_iff₀ p,mul_one]
  exact b

theorem phase_unfloor (ht : 1 < t) (hp : 0 < P)
    (v : phasePrice d a b (finiteSize t a) P ≤ K) :
    ((b:ℝ)*P^a)^d*(t^a)^(d-1) ≤ K*2^(d-1) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (finite_size ht a).2.1 (d-1))
    (by positivity : 0 ≤ ((b:ℝ)*P^a)^d)) ?_
  rw [mul_pow (2:ℝ),mul_left_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right v (by positivity)

theorem phase_width (hd : 1 ≤ d) (ht : 1 < t) (hp : 0 < P)
    (nx : 1 < x) (kc : 1 ≤ K) (e : x^d*(P^d*t^(d-1)) = 1)
    (v : phasePrice d a b (finiteSize t a) P ≤ K) :
    (b:ℝ) ≤ (K*2^(d-1))*x^a := by
  have c : 1 ≤ K*2^(d-1) := one_le_mul_of_one_le_of_one_le kc (one_le_pow₀ (by norm_num))
  have g := pow_le_pow_right₀ c hd
  rw [pow_one] at g
  have z := mul_le_mul_of_nonneg_right (phase_unfloor ht hp v)
    (pow_nonneg (show 0 ≤ x^a by positivity) d)
  have f : ((b:ℝ)*P^a)^d*(t^a)^(d-1)*(x^a)^d = (b:ℝ)^d := by
    calc
      _ = (b:ℝ)^d*(x^d*(P^d*t^(d-1)))^a := by simp only [mul_pow,← pow_mul]; ring
      _ = _ := by rw [e,one_pow,mul_one]
  rw [f] at z
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by omega : d ≠ 0)).mp
  rw [mul_pow (K*2^(d-1))]
  exact z.trans (mul_le_mul_of_nonneg_right g (by positivity))

end FormalResearch.Discrete.Paths.Fan
