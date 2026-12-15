import FormalResearch.Discrete.FanTailBase

/-!
# A two-sided bound at every degree

Charge low rows by their complete mixed cylinders. The
surviving rows can all be paid at once up to clipping at p.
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



theorem tail_lower (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    min P (surviving p R P) ≤ P*starMass d p R := by
  let G (i y : V) := hit R y i
  have t := Fan.one_copy (show 0 < d by omega)
  rcases le_or_gt P (surviving p R P) with k|k
  · rw [min_eq_left k]
    have w := star_prepaid t hp pl one_pos e (all_high (β:=p 0) (G:=G) hp k _)
    exact le_mul_of_one_le_right hp.le (inverse_feasible one_pos w)
  rw [min_eq_right k.le]
  have z := (surviving_pos e).le
  obtain ⟨a,_,_⟩ := remaining_spec hp pl z k
  have w := orValue_pos d hp pl a.1 a.2
  have ht := premium_prepaid (β:=p 0) (G:=G) (w:=p 1)
    (J:=children (starCopies 1 d) (.inl 0)) (by rw [copies_active]; exact hd) hp pl
    ((row_mean p R).trans e) k
  rw [copies_active] at ht
  have f := inverse_feasible w (star_prepaid t hp pl w e ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f hp.le)
  rw [remaining_cap hd hp pl z k]
  exact le_min k.le (le_add_of_nonneg_right (mul_nonneg
    (le_min (sub_nonneg.mpr (surviving_one p R P)) hp.le) (pow_nonneg a.1 _)))

theorem tail_clipped (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    P * starMass d p R ≤ min P (clippedMean (p 1) (rowMass p R) P d) := by
  obtain ⟨v,_,u⟩ := single_price hd hp pl e
  have w := clipped_necessary (Fan.one_copy (by omega : 0 < d)) hp e u
  rw [copies_active,inv_le_inv₀ (row_value_pos hp e _) v] at w
  have f := mul_le_mul_of_nonneg_left w hp.le
  rwa [rowValue,clippedValue,mul_min_of_nonneg _ _ hp.le,mul_one,mul_div_cancel₀ _ hp.ne'] at f

def LowRatio (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P q : ℝ) :=
  ∀ i, rowMass p R i < P → rowMass p R i / P ≤ q

theorem low_moment_le (hp : 0 < P) (e : Paths.density p R = P)
    (g : LowRatio p R P q) (d : ℕ) :
    clippedMean (p 1) (rowMass p R) P d ≤ surviving p R P + (1-surviving p R P)*q^d := by
  have f := (weight_means (b₀:=rowMass p R) hp ((row_mean p R).trans e)).1
  rw [clipped_split (b₀:=rowMass p R) hp (fun _ => Law.mass_nonneg _ _),surviving,highMass,← f,sum_mul]
  apply add_le_add_right
  unfold lowMoment
  apply sum_le_sum
  intro i _
  unfold lowWeight
  split
  next v =>
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (Law.mass_nonneg _ _) hp.le) (g i v) _) ((p 1).nn i)
  simp

theorem tail_envelope (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (g : LowRatio p R P q) :
    min P (surviving p R P) ≤ P*starMass d p R ∧
    P*starMass d p R ≤ min P (surviving p R P + (1-surviving p R P)*q^d) :=
  ⟨tail_lower hd hp pl e,(tail_clipped hd hp pl e).trans
    (min_le_min_left _ (low_moment_le hp e g d))⟩
end FormalResearch.Discrete.Paths.Fan
