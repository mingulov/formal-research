import FormalResearch.Discrete.FanMarkLog

/-!
# Uniform leading constant on thin rectangles

For each tolerance fix the density first. Row sizes up to a small
multiple of the logarithm then incur only that relative error.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {A : Pattern 2 I E} {U J : Finset I} {C p ε : ℝ}

theorem log_window (h : Universal A C) (r : Repeats A U J) (hs : 1 ≤ U.card)
    (hd : 2 ≤ J.card) (hp : 0 < p) (pl : p < 1)
    (large : 1/p ≤ log J.card) (thin : (U.card:ℝ) ≤ p/(-log p)*log J.card) :
    (1-3*p)*J.card ≤ C*log J.card := by
  have n := neg_pos.mpr (log_neg hp pl)
  rw [div_mul_eq_mul_div,le_div_iff₀ n] at thin
  rw [div_le_iff₀ hp] at large
  have z : log J.card - U.card*log p + (1-p) ≤ (1+2*p)*log J.card := by
    linarith only [thin,large,hp]
  have b := (repeated_log h r hs hd hp pl).trans
    (mul_le_mul_of_nonneg_left z (zero_le_one.trans (universal_ge h)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+2*p)
  linarith only [b,mul_nonneg (sq_nonneg p) (Nat.cast_nonneg (α:=ℝ) J.card)]

theorem broad_lower (h : Universal A C) (r : Repeats A U J) (hs : 1 ≤ U.card)
    (hd : 2 ≤ J.card) :
    (J.card:ℝ) ≤ 2*C * (log J.card + U.card + 1) := by
  have b := repeated_log h r hs hd (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have f : -(1:ℝ) ≤ log (1/2) := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/2)
    norm_num at this
    exact this
  have a : log J.card - U.card*log (1/2) + (1-1/2) ≤ log J.card + U.card + 1 := by
    linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) U.card)]
  linarith only [b.trans (mul_le_mul_of_nonneg_left a (zero_le_one.trans (universal_ge h)))]

theorem repeated_leading (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] {A : Pattern 2 I E} {U J : Finset I},
      U.Nonempty → N ≤ J.card → (U.card:ℝ) ≤ δ * log J.card →
      Repeats A U J → ∀ C, Universal A C → (1-ε)*J.card/log J.card ≤ C := by
  let p := min (ε/3) (1/2)
  have hp : 0 < p := by unfold p; positivity
  have pl : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ps : 1-ε ≤ 1-3*p := by linarith only [show p ≤ ε/3 from min_le_left _ _]
  have a : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,g⟩ := eventually_atTop.1 ((eventually_ge_atTop (2:ℕ)).and (a.eventually
    (eventually_ge_atTop (1/p))))
  refine ⟨p/(-log p),div_pos hp (neg_pos.mpr (log_neg hp pl)),N,(g N le_rfl).1,?_⟩
  intro I E _ _ A U J hs hd thin r C h
  obtain ⟨l,u⟩ := g J.card hd
  rw [div_le_iff₀ (log_pos (by exact_mod_cast (show 1 < J.card by omega)))]
  exact (mul_le_mul_of_nonneg_right ps (by positivity)).trans
    (log_window h r (card_pos.mpr hs) l hp pl u thin)

end FormalResearch.Discrete.Paths.Fan
