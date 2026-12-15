import FormalResearch.Discrete.FanTailShape

/-!
# Exact finite maximizers throughout the crossover window

A fixed slack above exp(−t)+exp(−2t) pays for the denominator.
The room condition is automatic in every bounded translate of
the threshold, eventually in the side length.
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



theorem room_of_bounds (v : 0 < x) (t : 0 ≤ a) (l : a ≤ x) (z : a ≤ d/x^2)
    (w : x*widthQ x^d + (x*widthQ x^d)^2 + a*widthQ x^d < a) :
    widthRoom x d (a/x) := by
  refine ⟨div_nonneg t v.le,(div_le_one v).mpr l,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)] at z
    field_simp
    exact z
  field_simp
  linarith only [w,mul_nonneg v.le (sq_nonneg (widthQ x^d))]

theorem room_eventually {N : ℕ → ℝ} {D : ℕ → ℕ}
    (l : Tendsto N atTop atTop)
    (u : Tendsto (fun n => (D n:ℝ)/(N n)^2 - log (N n)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ∃ t, widthRoom (N n) (D n) t := by
  let a := exp (-x) + exp (-x)^2 + 1
  have v : 0 ≤ a := by unfold a; positivity
  have y := width_power_limit l u
  have g : Tendsto (fun n => widthQ (N n) ^ D n) atTop (𝓝 0) := by
    refine (y.div_atTop l).congr' ?_
    filter_upwards [l.eventually_gt_atTop 0] with n p
    exact mul_div_cancel_left₀ _ p.ne'
  have r := (y.add (y.pow 2)).add (g.const_mul a)
  have f : Tendsto (fun n => (D n:ℝ)/(N n)^2) atTop atTop := by
    exact (u.add_atTop (tendsto_log_atTop.comp l)).congr (fun n => by
      simp only [Function.comp_apply,sub_add_cancel])
  filter_upwards [l.eventually_gt_atTop 0,l.eventually_ge_atTop a,f.eventually_ge_atTop a,
    r.eventually_lt_const (show exp (-x)+exp (-x)^2+a*0 < a by unfold a; linarith)]
    with n p b c d
  exact ⟨_,room_of_bounds p v b c d⟩
end FormalResearch.Discrete.Paths.Fan
