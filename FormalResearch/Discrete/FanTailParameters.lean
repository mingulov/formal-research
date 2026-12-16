import FormalResearch.Discrete.FanTailUpper

/-!
# The extremal one-hole family

Take a single universal row and let every other row
reject one common column. This saturates both width bounds
simultaneously.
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



def widthP (x : ℝ) := widthTop x / x

theorem width_pp (v : 1 < x) :
    0 < 1/x ∧ 1/x < widthP x ∧ widthP x < 1 ∧ 1-1/x ≤ widthP x := by
  have n := zero_lt_one.trans v
  have u := sub_pos.mpr v
  have t : 1 < widthTop x := lt_add_of_pos_right _ (by positivity)
  refine ⟨by positivity,(div_lt_div_iff_of_pos_right n).mpr t,?_,?_⟩
  · rw [widthP,div_lt_one n,widthTop]
    field_simp
    linarith
  rw [widthP,widthTop]
  field_simp
  linarith

theorem width_parameters (v : 1 < x) :
    widthQ x = remainingPoint (widthP x) (1/x) ∧
    universalShare (widthP x) (widthQ x) = 1/x ∧
    widthP x*widthQ x = 1-1/x := by
  obtain ⟨a,b,c,_⟩ := width_pp v
  have n := zero_lt_one.trans v
  have f := sub_pos.mpr v
  have u : 0 < x*(x-1)+1 := by positivity
  have w : widthQ x = remainingPoint (widthP x) (1/x) := by
    have t : 0 < widthTop x := zero_lt_one.trans_le (width_range v.le).2.2
    have g : 0 < 1-1/x := sub_pos.mpr (b.trans c)
    unfold widthQ remainingPoint widthP
    field_simp
    unfold widthTop
    field_simp
    ring
  refine ⟨w,by rw [w]; exact (remaining_spec (a.trans b) c a.le b).2.1,?_⟩
  unfold widthP widthQ widthTop
  field_simp
  ring

theorem widthBound_one (v : 1 ≤ x) (d : ℕ) : 1 ≤ widthBound x d :=
  le_min (width_range v).2.2 (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr v) (pow_nonneg (width_range v).1 _)))

theorem width_value (v : 1 < x) (h : 2 ≤ d) :
    orValue d (widthP x) (widthQ x) = widthBound x d / widthTop x := by
  obtain ⟨a,b,c,f⟩ := width_pp v
  have n := zero_lt_one.trans v
  have t := zero_lt_one.trans_le (width_range v.le).2.2
  have m := remaining_cap h (a.trans b) c a.le b
  rw [← (width_parameters v).1,min_eq_left f] at m
  have g := congrArg (fun y : ℝ => x*y) m
  rw [← mul_assoc,mul_min_of_nonneg _ _ n.le,mul_add,← mul_assoc x (1-1/x),
    show x*widthP x = widthTop x by rw [widthP,mul_div_cancel₀ _ n.ne'],
    show x*(1/x)=1 by field_simp,show x*(1-1/x)=x-1 by field_simp] at g
  rw [eq_div_iff t.ne',mul_comm]
  exact g
end FormalResearch.Discrete.Paths.Fan
