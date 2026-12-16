import FormalResearch.Discrete.FanTailSup

/-!
# Control the discrete exponent without replacing the base

The correction between the exact decay rate and 1/n²
is O(n⁻³), small even on the n² log n scale.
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



theorem width_log (h : 2 ≤ x) :
    0 < widthQ x ∧ 1 ≤ x^2 * (-log (widthQ x)) ∧ x^2 * (-log (widthQ x)) ≤ 1+2/x := by
  have v : 0 < x := by linarith
  have f : 0 < x-1 := by linarith
  have n : 0 < x*(x-1) := mul_pos v f
  have w : 0 < x*(x-1)+1 := by positivity
  have g : 0 < widthQ x := div_pos n w
  refine ⟨g,?_,?_⟩
  · have t := log_le_sub_one_of_pos g
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_le_neg t) (sq_nonneg x))
    unfold widthQ
    field_simp
    linarith
  have t := one_sub_inv_le_log_of_pos g
  refine (mul_le_mul_of_nonneg_left (neg_le_neg t) (sq_nonneg x)).trans ?_
  unfold widthQ
  rw [inv_div]
  field_simp
  linarith

theorem width_log_error (h : 2 ≤ x) (d : ℕ) :
    0 ≤ d*(-log (widthQ x)) - d/x^2 ∧
    d*(-log (widthQ x)) - d/x^2 ≤ 2*((d:ℝ)/x^2)/x := by
  have v : 0 < x := by linarith
  obtain ⟨_,u,f⟩ := width_log h
  have a := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (d:ℝ)/x^2)
  have b := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (d:ℝ)/x^2)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at a b
  rw [show 2*((d:ℝ)/x^2)/x = (d:ℝ)/x^2*(2/x) by ring]
  constructor <;> linarith only [a,b]

theorem width_log_limit {N : ℕ → ℝ} {D : ℕ → ℕ}
    (l : Tendsto N atTop atTop)
    (u : Tendsto (fun n => (D n:ℝ)/(N n)^2 - log (N n)) atTop (𝓝 x)) :
    Tendsto (fun n => log (N n) + D n * log (widthQ (N n))) atTop (𝓝 (-x)) := by
  have a : Tendsto (fun n => log (N n)/N n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp l
  have b : Tendsto (fun n => 2*((D n:ℝ)/(N n)^2)/N n) atTop (𝓝 0) := by
    have c := ((u.div_atTop l).add a).const_mul 2
    rw [zero_add,mul_zero] at c
    exact c.congr (fun n => by ring)
  have g : Tendsto (fun n => D n * (-log (widthQ (N n))) - (D n:ℝ)/(N n)^2)
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    ((l.eventually (eventually_ge_atTop 2)).mono fun i t => (width_log_error t (D i)).1)
    ((l.eventually (eventually_ge_atTop 2)).mono fun i t => (width_log_error t (D i)).2)
  have z := (u.add g).neg
  rw [add_zero] at z
  exact z.congr (fun n => by ring)
end FormalResearch.Discrete.Paths.Fan
