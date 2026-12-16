import FormalResearch.Discrete.FanRent

/-!
# The improved rectangle normalizer

The hard case is small total clipping mass. In that case the
simultaneous projections, not the alphabet size, bound the tail.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem overflow_budget (hs : 1 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R)
    (hη : 0 < η) (h : η ≤ 1/8)
    (small : normal d p R U ≤ (η^2 * Paths.density p R)^U.card) :
    (iid I (p 1)).av (fun x => overflow η (Paths.density p R) (ratioAt p R U x)) ≤
      η * normal d p R U := by
  rcases hs.eq_or_lt with e|e
  · have g (x : I → V) : overflow η (Paths.density p R) (ratioAt p R U x) = 0 := by
      unfold overflow ratioAt
      rw [← e,pow_one,mul_div_cancel₀ _ hp.ne',if_neg]
      exact not_lt.mpr ((Law.mass_one _ _).trans (by linarith))
    simp only [g,Law.av_const]
    exact mul_nonneg hη.le (normal_pos hd hp U).le
  exact overflow_small e hd hp hη h small

theorem small_rent (hs : 1 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R)
    (hη : 0 < η) (h : η ≤ 1/8) (hr : retained d ≤ η)
    (small : normal d p R U ≤ (η^2 * Paths.density p R)^U.card) :
    rent η d * baseAt p R U ≤ (1-Paths.density p R+6*η) * normal d p R U := by
  have g : (iid I (p 1)).av (fun x => ratioAt p R U x-1+rent η d) ≤
      (iid I (p 1)).av (fun x => (1-Paths.density p R+5*η)*loadAt d p R U x +
        overflow η (Paths.density p R) (ratioAt p R U x)) :=
    Law.av_le _ (fun x => rent_clip hd (Law.mass_one _ _) hη hr (ratio_nonneg _ _ _ x))
  rw [Law.av_add,Law.av_sub,ratio_mean,Law.av_const,Law.av_const,Law.av_add,Law.av_scale] at g
  have b : rent η d ≤ 1 := by unfold rent; linarith [shift_pos hη hd]
  have z := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (base_ge hp U))
  have k := overflow_budget hs hd hp hη h small
  unfold normal at *
  linarith only [z,k,g]

theorem normalizer_rent (hs : 1 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R)
    (hη : 0 < η) (h : η ≤ 1/8)
    (hr : 2 * retained d ≤ η * (η^2 * Paths.density p R)^U.card) :
    rent η d * baseAt p R U ≤ (1-Paths.density p R+6*η) * normal d p R U := by
  have pl : Paths.density p R ≤ 1 := Law.mass_one _ _
  have g : retained d ≤ η := by
    have e : η^2 * Paths.density p R ≤ 1 := mul_le_one₀
      (pow_le_one₀ hη.le (by linarith)) hp.le pl
    linarith only [hr,mul_le_of_le_one_right hη.le (pow_le_one₀ (n:=U.card) (by positivity) e),
      (retained_spec hd).1]
  rcases le_total (normal d p R U) ((η^2 * Paths.density p R)^U.card) with small|large
  · exact small_rent hs hd hp hη h g small
  have n := normal_pos hd hp U
  have B := base_ge hp U
  have q := mul_le_mul_of_nonneg_left large hη.le
  have b := mul_le_mul_of_nonneg_left (base_le hd p R U) (retained_spec hd).1.le
  have c := mul_le_mul_of_nonneg_right g n.le
  have u := mul_nonneg (show 0 ≤ 1-Paths.density p R + 4*η by linarith) n.le
  unfold rent
  linarith only [hr,q,b,c,u,(retained_spec hd).1,mul_nonneg (shift_pos hη hd).le
    (zero_le_one.trans B)]

end FormalResearch.Discrete.Paths.Fan
