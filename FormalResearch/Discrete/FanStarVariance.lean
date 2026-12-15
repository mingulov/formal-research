import FormalResearch.Discrete.FanStarGeometry

/-!
# Quantitative stability under the rejection law

Taking the quadratic separation in the OR cost through the
one-row guarantee controls the whole rejected degree distribution.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


theorem degree_mixed_bound (r : Rectangle D {i} J) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (un : 0 ≤ u) (ul : u ≤ 1)
    (t : TwoDegrees p R (P*u)) (h : Atomic D p R C) :
    1 ≤ C * mixedBranch J.card P u := by
  have v := row_cover r e h
  rw [two_average (f:=fun x => min (P^J.card) (x^J.card)) t,universal_rows hp pl ul e t,
    one_pow,min_eq_left (pow_le_one₀ hp.le pl.le),
    min_eq_right (pow_le_pow_left₀ (mul_nonneg hp.le un) (mul_le_of_le_one_right hp.le ul) _),
    mul_pow] at v
  apply le_of_mul_le_mul_right _ (mul_pos hp (pow_pos hp J.card))
  rw [one_mul]
  refine v.trans_eq ?_
  unfold mixedBranch
  field_simp

def rejectionDeviation (pl : P < 1) (e : Paths.density p R = P) (u : ℝ) :=
  (rejected pl e).av fun i => (rowPoint p R P i-u)^2

theorem deviation_nonneg (pl : P < 1) (e : Paths.density p R = P) (u : ℝ) :
    0 ≤ rejectionDeviation pl e u :=
  sum_nonneg (fun _ _ => mul_nonneg (Law.nn _ _) (sq_nonneg _))

theorem mixed_stability (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (k : MixedControl d P u W A) :
    W+A*rejectionDeviation pl e u ≤ rowFloor p R P d := by
  rw [floor_rejected pl e]
  have z := Law.av_le (rejected pl e) fun i => k.2.2.2.2.2 _ (rowPoint_mem p R hp i)
  rw [Law.av_add,Law.av_const,Law.av_scale] at z
  exact z

theorem deviation_zero (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (ul : u < 1) : rejectionDeviation pl e u = 0 ↔ TwoDegrees p R (P*u) := by
  have h (v) : (rejected pl e).p v = (p 1).p v * ((1-rowMass p R v)/(1-P)) := rfl
  constructor
  · intro z v hv
    rcases (Law.mass_one (p 0) (fun y => hit R y v)).eq_or_lt with t|t
    · exact Or.inl t
    right
    have vp : 0 < (rejected pl e).p v := by
      rw [h]
      exact mul_pos hv (div_pos (sub_pos.mpr t) (sub_pos.mpr pl))
    have s : (rejected pl e).p v*(rowPoint p R P v-u)^2 ≤ rejectionDeviation pl e u :=
      single_le_sum (f:=fun i => (rejected pl e).p i*(rowPoint p R P i-u)^2)
        (fun _ _ => mul_nonneg (Law.nn _ _) (sq_nonneg _)) (mem_univ v)
    rw [z] at s
    have g : rowPoint p R P v = u := by
      nlinarith only [nonpos_of_mul_nonpos_right s vp]
    change min 1 (rowMass p R v/P) = u at g
    have a := (min_eq_iff.mp g).resolve_left (fun x => ul.ne' x.1)
    rw [mul_comm]
    exact (div_eq_iff hp.ne').mp a.1
  intro t
  unfold rejectionDeviation
  conv_rhs => rw [← (rejected pl e).av_const 0]
  apply Law.av_congr
  intro v hv
  rw [h] at hv
  have pos := pos_of_mul_pos_left hv
    (div_nonneg (sub_nonneg.mpr (Law.mass_one _ _)) (sub_pos.mpr pl).le)
  rcases t v pos with g|g
  · simp [g] at hv
  · change (min 1 (rowMass p R v/P)-u)^2 = 0
    rw [g,mul_div_cancel_left₀ _ hp.ne',min_eq_right ul.le]
    ring
end FormalResearch.Discrete.Paths.Fan
