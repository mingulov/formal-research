import FormalResearch.Discrete.FanORGap

/-!
# Projection bounds near a complete relation

Here the natural scale is (1−p)/p^s. Replacing just one earlier
letter loses at most this much normalized score on average.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def stepAt (s : ℕ) (P : ℝ) := (1-P)/P^s

theorem step_pos (s : ℕ) (hp : 0 < P) (pl : P < 1) :
    0 < stepAt s P := div_pos (sub_pos.mpr pl) (pow_pos hp _)

theorem step_ge (s : ℕ) (hp : 0 < P) (pl : P < 1) :
    1-P ≤ stepAt s P := le_div_self (sub_nonneg.mpr pl.le) (pow_pos hp _) (pow_le_one₀ hp.le pl.le)

omit [Fintype I] [DecidableEq I] in
theorem ratio_ceiling (hp : 0 < Paths.density p R) (U : Finset I) (x : I → V) :
    ratioAt p R U x-1 ≤ U.card * stepAt U.card (Paths.density p R) := by
  have g : 1-Paths.density p R^U.card ≤ U.card*(1-Paths.density p R) :=
    (at_least_one_trial _ hp.le (Law.mass_one _ _)).2
  rw [ratioAt,stepAt,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (pow_pos hp _),
    add_mul,div_mul_cancel₀ _ (pow_pos hp _).ne']
  have v : volume p R U x ≤ 1 := Law.mass_one _ _
  linarith only [v,g]

omit [Fintype I] [DecidableEq I] in
theorem ratio_paid (hp : 0 < Paths.density p R) (U : Finset I) (x : I → V) (d : ℕ) :
    ratioAt p R U x-1 ≤ U.card * stepAt U.card (Paths.density p R) * loadAt d p R U x := by
  have g := ratio_ceiling hp U x
  rcases le_total (ratioAt p R U x) 1 with h|h
  · have a : 0 ≤ stepAt U.card (Paths.density p R) :=
      div_nonneg (sub_nonneg.mpr (Law.mass_one _ _)) (pow_nonneg hp.le _)
    exact (sub_nonpos.mpr h).trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) a)
      (loadAt_nn _ _ _ _ _))
  have b : 1 ≤ loadAt d p R U x := le_min h (one_le_pow₀ h)
  exact g.trans (le_mul_of_one_le_right ((sub_nonneg.mpr h).trans g) b)

theorem one_refresh (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I)
    (x : I → V) (i : I) :
    volume p R U x ≤ refresh (p 1) {i} (volume p R U) x + (1-Paths.density p R) := by
  let f (z : I → V) (y : V) := common R U (splice {i} x z) y
  change (p 0).mass (common R U x) ≤
    (iid I (p 1)).av (fun z => (p 0).mass (f z)) + _
  rw [mass_flip _ _ f,← column_mean p R,← (p 0).av_const 1,← Law.av_sub,
    ← Law.av_add,Law.mass]
  apply Law.av_le
  intro y
  by_cases e : common R U x y
  · rw [if_pos e]
    have b : column p R y ≤ (iid I (p 1)).mass (fun z => f z y) := response p R U x i y e
    linarith only [b]
  rw [if_neg e]
  exact add_nonneg (Law.mass_nonneg _ _) (sub_nonneg.mpr (Law.mass_one _ _))

theorem step_refresh (hp : 0 < Paths.density p R) (U : Finset I) (x : I → V)
    (i : I) (d : ℕ) :
    ratioAt p R U x-1 ≤ stepAt U.card (Paths.density p R) *
      (1+U.card*refresh (p 1) {i} (loadAt d p R U) x) := by
  have g : ratioAt p R U x ≤ refresh (p 1) {i} (ratioAt p R U) x +
      stepAt U.card (Paths.density p R) := by
    have e := div_le_div_of_nonneg_right (one_refresh p R U x i) (pow_nonneg hp.le U.card)
    rw [add_div] at e
    simp only [refresh,ratioAt,stepAt,Law.av,← mul_div_assoc,← sum_div] at e ⊢
    exact e
  have e := (iid I (p 1)).av_le (fun z => ratio_paid hp U (splice {i} x z) d)
  rw [Law.av_sub,Law.av_const,Law.av_scale] at e
  unfold refresh at *
  linarith only [g,e]

end FormalResearch.Discrete.Paths.Fan
