import FormalResearch.Discrete.FanPhasePrice

/-!
# A strict enlargement of the low-density odds
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t ε : ℝ}

theorem phase_room (u : t*P < h) :
    ∃ ε : ℝ, 0 < ε ∧ (1+3*ε)^2*(t*P) ≤ h := by
  have a : Tendsto (fun y : ℝ => (1+3*y)^2*(t*P)) (𝓝[>] (0:ℝ)) (𝓝 (t*P)) := by
    have b : Continuous (fun y : ℝ => (1+3*y)^2*(t*P)) := by fun_prop
    simpa using b.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have r : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  exact (r.and (a.eventually (ge_mem_nhds u))).exists

theorem phase_tilt (hp : 0 < P) (pl : P ≤ 1/2) (n : 0 < δ) (l : δ ≤ 1/16) :
    ∃ h t ε α γ : ℝ, 0 < h ∧ h ≤ 1 ∧ P+h-1 = δ*P ∧
      1 < t ∧ 1-P < t*P ∧ t*P ≤ 1 ∧ 0 < ε ∧
      0 < α ∧ α ≤ 1 ∧ α < γ ∧ h*α = P*(1+2*ε) ∧ γ*t ≤ 1 ∧ h*γ^2*t ≤ P := by
  let h := 1-P+δ*P
  let t := (1-P+δ*P/2)/P
  have v : t*P = 1-P+δ*P/2 := div_mul_cancel₀ _ hp.ne'
  have b : 1-P < t*P := by linarith only [v,mul_pos n hp]
  have u : t*P < h := by unfold h; linarith only [v,mul_pos n hp]
  have hh : h ≤ 1 := by unfold h; nlinarith only [hp,l]
  have nt : 1 < t := (mul_lt_mul_iff_left₀ hp).mp (by linarith only [b,pl])
  have nh : 0 < h := (by positivity : 0 < t*P).trans u
  obtain ⟨ε,e,w⟩ := phase_room u
  let α := P*(1+2*ε)/h
  let γ := P*(1+3*ε)/h
  have ag : α < γ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (by linarith only [e]) hp) nh
  have ng : 0 < γ := by unfold γ; positivity
  have gt : γ*t ≤ 1 := by
    unfold γ
    rw [div_mul_eq_mul_div,div_le_one nh]
    have a : 1+3*ε ≤ (1+3*ε)^2 := by nlinarith only [e,sq_nonneg ε]
    linarith only [w,mul_le_mul_of_nonneg_right a (show 0 ≤ t*P by positivity)]
  refine ⟨h,t,ε,α,γ,nh,hh,by unfold h; ring,nt,b,u.le.trans hh,e,
    by unfold α; positivity,ag.le.trans ((le_mul_of_one_le_right ng.le nt.le).trans gt),ag,
    mul_div_cancel₀ _ nh.ne',gt,?_⟩
  unfold γ
  rw [div_pow,← mul_div_assoc h,div_mul_eq_mul_div,div_le_iff₀ (pow_pos nh _)]
  linarith only [mul_le_mul_of_nonneg_left w (mul_pos hp nh).le]

end FormalResearch.Discrete.Paths.Fan
