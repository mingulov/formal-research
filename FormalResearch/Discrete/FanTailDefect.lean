import FormalResearch.Discrete.FanTailGain

/-!
# Irregular profiles have a uniform strict gap

A doubled high-row mass costs a factor two in the tail.
Below the density cutoff the loss instead comes from the
missing column and grows at least linearly with d/n³.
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



theorem width_defect [Nontrivial V] (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (t : ¬widthRegular (uniformPair V) R (Fintype.card V))
    (r : widthRoom (Fintype.card V) d u) :
    let n := (Fintype.card V:ℝ)
    starContrast (uniformPair V) R d k ≤ 1+(n-1)*widthQ n ^ d / (1+u) := by
  intro n
  let a := surviving (uniformPair V) R P
  have v : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have g : 1 ≤ n := by linarith
  have z := r.1
  have b : 0 < 1+u := by positivity
  have s := width_range g
  have y := width_density hp pl e
  rcases width_cases hp pl e with c|c|c
  · exact False.elim (t c)
  · have l : 1 ≤ ((n-1)/2+1)*a := by
      change 2 ≤ n*a at c
      have j : 0 < a := surviving_pos e
      linarith
    have q : LowRatio (uniformPair V) R P (widthQ n) := fun i f => (width_low hp pl e i f).2
    have f := (contrast_le hd hk hp pl e q s.1 s.2.2 (by linarith) y l).trans (min_le_right _ _)
    refine f.trans (add_le_add_right ?_ _)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr g) (pow_nonneg s.1 _)) b (by linarith only [r.2.1])
  have q : LowRatio (uniformPair V) R P (secondQ n) := second_low hp c e
  have w : 1 ≤ (n-1+1)*a := by rw [sub_add_cancel]; exact width_count e
  have f := (contrast_le hd hk hp pl e q (second_factor v).1 s.2.2
    (sub_nonneg.mpr g) y w).trans (min_le_right _ _)
  refine f.trans (add_le_add_right ?_ _)
  rw [le_div_iff₀ b,mul_assoc]
  exact mul_le_mul_of_nonneg_left (second_power v r.2.2.1) (sub_nonneg.mpr g)

theorem width_maximizer [Nontrivial V] (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) (hd : 2 ≤ d)
    (r : widthRoom (Fintype.card V) d u) :
    let n := (Fintype.card V:ℝ)
    let T := starContrast (uniformPair V) R d (2*d)
    T ≤ widthBound n d / widthBound n (2*d) ∧
    (T = widthBound n d / widthBound n (2*d) ↔ widthRegular (uniformPair V) R n) := by
  intro n T
  have v : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  by_cases a : widthRegular (uniformPair V) R n
  · have t := regular_contrast (by exact_mod_cast (Fintype.one_lt_card (α:=V))) a hd
      (show 2 ≤ 2*d by omega)
    exact ⟨t.le,iff_of_true t a⟩
  have m := (width_defect hp pl e hd (show 2 ≤ 2*d by omega) a r).trans_lt (width_gain v r)
  exact ⟨m.le,iff_of_false m.ne a⟩
end FormalResearch.Discrete.Paths.Fan
