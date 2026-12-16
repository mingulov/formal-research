import FormalResearch.Discrete.FanTailWidth

/-!
# Sharp uniform ratio ceiling

At least one row survives. The strict row constraint also
bounds the density at fixed surviving mass, giving the
second branch of a sharp envelope.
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



theorem width_count [Nonempty V] (e : Paths.density (uniformPair V) R = P) :
    1 ≤ (Fintype.card V:ℝ) * surviving (uniformPair V) R P := by
  obtain ⟨i,_,_,t⟩ := surviving_row e
  have n : 0 < (Fintype.card V:ℝ) := by positivity
  change (Fintype.card V:ℝ)⁻¹ ≤ _ at t
  exact (inv_le_iff_one_le_mul₀ n).mp t |>.trans_eq (mul_comm _ _)

theorem width_density [Nonempty V] (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) :
    P ≤ widthTop (Fintype.card V) * surviving (uniformPair V) R P := by
  let n := (Fintype.card V:ℝ)
  let a := surviving (uniformPair V) R P
  let p := uniformPair V
  have g : 1 ≤ n := by unfold n; exact_mod_cast (Fintype.card_pos (α:=V))
  have v : 0 < n := zero_lt_one.trans_le g
  let F (i : V) := if P ≤ rowMass p R i then (1:ℝ) else 0
  have u : (p 1).av F = a := (surviving_event p R P).symm
  have h (i : V) : rowMass p R i ≤ (n-1)/n + (1/n)*F i := by
    unfold F
    split
    · have t : rowMass p R i ≤ 1 := Law.mass_one _ _
      rw [mul_one,← add_div,sub_add_cancel,div_self v.ne']
      exact t
    next t =>
      rw [mul_zero,add_zero]
      exact (width_low hp pl e i (lt_of_not_ge t)).1
  have y := (p 1).av_le h
  have z : (p 1).av (rowMass p R) = P := (row_mean p R).trans e
  rw [z,Law.av_add,Law.av_const,Law.av_scale,u] at y
  have c : 1 ≤ n*a := width_count e
  change P ≤ (1+(n-1)^2/n)*a
  refine y.trans ?_
  have t := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr g)
  field_simp
  linarith only [t]

theorem width_upper [Nonempty V] (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density (uniformPair V) R = P) :
    starContrast (uniformPair V) R d k ≤ widthBound (Fintype.card V) d := by
  have h : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=V))
  have u := width_range h
  exact contrast_le hd hk hp pl e (fun i t => (width_low hp pl e i t).2)
    u.1 u.2.2 (sub_nonneg.mpr h) (width_density hp pl e) (by rw [sub_add_cancel]; exact width_count e)
end FormalResearch.Discrete.Paths.Fan
