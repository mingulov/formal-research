import FormalResearch.Discrete.FanFiniteSector

/-!
# Spending a strict rate gap on the high-sector excess
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ}

theorem finite_tilt (hd : 1 ≤ d) (ht : 1 < t)
    (p : 1/(1+t) < P) (pl : P < 1) (v : t*P ≤ 1) :
    ∃ Q ε α γ : ℝ, 0 < Q ∧ Q < 1 ∧ finiteBound d t < Q^d ∧
      0 < ε ∧ 0 < α ∧ α ≤ 1 ∧ α < γ ∧ 1 ≤ t*γ ∧
      t*P*α = P*(1+2*ε) ∧ Q^d*(t*P)*γ^d ≤ P^(d+1) := by
  let R := (1/(1+t)+P)/2
  have a : 1/(1+t) < R := by unfold R; linarith only [p]
  have b : R < P := by unfold R; linarith only [p]
  have tp := zero_lt_one.trans ht
  have r : 0 < R := (by positivity : 0 < 1/(1+t)).trans a
  have y : t*R ≤ 1 := (mul_le_mul_of_nonneg_left b.le tp.le).trans v
  obtain ⟨Q,_,nq,lq,e,_⟩ := overlap_root hd
    (show 0 < R^d*t^(d-1) by positivity) (finite_bound_lt hd ht r (b.trans pl) y)
  let ε := min ((t-1)/3) ((P-R)/(3*R))
  have ne : 0 < ε := lt_min (by linarith) (div_pos (sub_pos.mpr b) (by positivity))
  have z : ε*(3*R) ≤ P-R := (le_div_iff₀ (by positivity : 0 < 3*R)).mp (min_le_right _ _)
  let α := (1+2*ε)/t
  let γ := (1+3*ε)/t
  have u : t*α = 1+2*ε := mul_div_cancel₀ _ tp.ne'
  have w : t*γ = 1+3*ε := mul_div_cancel₀ _ tp.ne'
  refine ⟨Q,ε,α,γ,nq,lq,?_,ne,by unfold α; positivity,?_,?_,by linarith only [ne,w],
    by linarith only [congrArg (fun x => x*P) u],?_⟩
  · rw [e]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ a (by positivity) (by omega)) (by positivity)
  · unfold α
    rw [div_le_one tp]
    linarith only [show ε ≤ (t-1)/3 from min_le_left _ _,ne]
  · exact (mul_lt_mul_iff_right₀ tp).mp (by linarith only [ne,u,w])
  have g : R*(t*γ) ≤ P := by rw [w]; linarith only [z]
  rw [e,show R^d*t^(d-1)*(t*P)*γ^d = (R*(t*γ))^d*P by
    rw [mul_pow,mul_pow,show t^d = t^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel hd]]
    ring,pow_succ P d]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg r.le (by linarith only [w,ne])) g d) (r.trans b).le

end FormalResearch.Discrete.Paths.Fan
