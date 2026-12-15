import FormalResearch.Discrete.FanTailLog

/-!
# The sharp n² log n window

The envelope tends to 1+exp(−x) when d/n²−log n tends to x.
Doubling the degree already reaches this limit on the
one-hole table, without sending the second probe to infinity first.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



theorem width_power_limit {N : ℕ → ℝ} {D : ℕ → ℕ}
    (l : Tendsto N atTop atTop)
    (u : Tendsto (fun n => (D n:ℝ)/(N n)^2 - log (N n)) atTop (𝓝 x)) :
    Tendsto (fun n => N n * widthQ (N n) ^ D n) atTop (𝓝 (exp (-x))) := by
  have t := (continuous_exp.tendsto _).comp (width_log_limit l u)
  apply t.congr'
  filter_upwards [l.eventually (eventually_ge_atTop 2)] with n en
  simp only [Function.comp_apply,exp_add,exp_log (by linarith : 0 < N n),
    exp_nat_mul,exp_log (width_log en).1]

theorem width_bound_limit {N : ℕ → ℝ} {D : ℕ → ℕ}
    (l : Tendsto N atTop atTop)
    (g : Tendsto (fun n => N n * widthQ (N n) ^ D n) atTop (𝓝 x)) :
    Tendsto (fun n => widthBound (N n) (D n)) atTop (𝓝 (1+x)) := by
  have a : Tendsto (fun n => widthQ (N n) ^ D n) atTop (𝓝 0) := by
    refine (g.div_atTop l).congr' ?_
    filter_upwards [l.eventually_gt_atTop 0] with n v
    exact mul_div_cancel_left₀ _ v.ne'
  have b : Tendsto (fun n => 1+(N n-1)*widthQ (N n)^D n) atTop (𝓝 (1+x)) := by
    have t := (tendsto_const_nhds (x:=(1:ℝ))).add (g.sub a)
    rw [sub_zero] at t
    exact t.congr fun n => by ring
  apply b.congr'
  filter_upwards [l.eventually_ge_atTop (4+|x|),
    b.eventually_lt_const (show 1+x < 2+|x| by linarith [le_abs_self x])] with n v w
  have t : 0 < N n := by linarith [abs_nonneg x]
  have z : N n-1 ≤ widthTop (N n) := by
    unfold widthTop
    field_simp
    linarith
  exact (min_eq_right (by linarith : 1 + (N n - 1) * widthQ (N n) ^ D n ≤ widthTop (N n))).symm

theorem width_transition {N : ℕ → ℝ} {D : ℕ → ℕ}
    (l : Tendsto N atTop atTop)
    (u : Tendsto (fun n => (D n:ℝ)/(N n)^2 - log (N n)) atTop (𝓝 x)) :
    Tendsto (fun n => widthBound (N n) (D n)) atTop (𝓝 (1+exp (-x))) ∧
    Tendsto (fun n => widthBound (N n) (2*D n)) atTop (𝓝 1) := by
  have a := width_power_limit l u
  refine ⟨width_bound_limit l a,?_⟩
  have b : Tendsto (fun n => N n * widthQ (N n) ^ (2*D n)) atTop (𝓝 0) := by
    apply ((a.mul a).div_atTop l).congr'
    filter_upwards [l.eventually_gt_atTop 0] with n v
    rw [two_mul,pow_add]
    field_simp
  simpa only [add_zero] using width_bound_limit (D:=fun n => 2*D n) l b
end FormalResearch.Discrete.Paths.Fan
