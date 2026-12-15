import FormalResearch.Discrete.FanWeightedSlice

/-!
# The two-weight normalizer

The cheaper front score pays earlier pins. The larger rear score
pays nonempty later pins, after the least-degree test.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I)

def early (x : I → V) := score p R U (front p R U.card) x
def late (d : ℕ) (x : I → V) := score p R U (rear p R U.card d) x
def loadPair (d : ℕ) (x : I → V) := min (early p R U x) (late p R U d x ^ d)
def normalPair (d : ℕ) := (iid I (p 1)).av (loadPair p R U d)

variable {p R U}
variable (hs : 2 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R) (pl : Paths.density p R < 1)

include hp in
omit [Fintype I] [DecidableEq I] in
theorem early_nn (U : Finset I) (x : I → V) : 0 ≤ early p R U x :=
  score_nn _ _ _ (fun _ => (modest_spec _ hp _).1.le) _

include hd hp in
omit [Fintype I] [DecidableEq I] in
theorem late_nn (U : Finset I) (x : I → V) : 0 ≤ late p R U d x :=
  score_nn _ _ _ (fun _ => (boosted_price _ hd hp _).1.le) _

include hd hp in
omit [Fintype I] [DecidableEq I] in
theorem loadPair_nn (U : Finset I) (x : I → V) : 0 ≤ loadPair p R U d x :=
  le_min (early_nn hp _ _) (pow_nonneg (late_nn hd hp _ _) _)

include hp in
omit [Fintype I] [DecidableEq I] in
theorem early_late (U : Finset I) (d : ℕ) (x : I → V) :
    early p R U x ≤ late p R U d x := by
  apply Law.av_le
  intro y
  unfold available
  split
  · exact div_le_div_of_nonneg_right ((modest_spec U.card hp (column p R y)).2.trans
      (boosted_one _ d hp (Law.mass_one _ _) (Law.mass_one _ _))) (pow_nonneg hp.le _)
  · exact le_rfl

include hs hd hp in
omit [Fintype I] [DecidableEq I] in
theorem loadPair_floor (x : I → V) :
    early p R U x - gapAt U.card d (Paths.density p R) ≤ loadPair p R U d x := by
  apply tilted_floor hs hd hp (late_nn hd hp U x)
  rw [late,score,← Law.av_scale]
  apply Law.av_le
  intro y
  unfold available
  split
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (weight_ratio hs hd hp _) (pow_nonneg hp.le _)
  · simp

include hs hd hp in
theorem normalPair_bound :
    (1-gapAt U.card d (Paths.density p R)) * anchored p R U.card U.card ≤ normalPair p R U d := by
  have g := (iid I (p 1)).av_le (loadPair_floor hs hd hp)
  simp only [Law.av_sub,Law.av_const,early,score_mean] at g
  have h := mul_nonneg (gap_spec hs hd hp).1.le (sub_nonneg.mpr (anchoring U.card hp))
  exact le_trans (by linarith only [h]) g

include hs hd hp pl in
theorem normalPair_lower : 1-gapAt U.card d (Paths.density p R) ≤ normalPair p R U d :=
  (le_mul_of_one_le_right (sub_pos.mpr (gap_small hs hd hp pl)).le
    (anchoring U.card hp)).trans (normalPair_bound hs hd hp)

include hs hd hp pl in
theorem normalPair_pos : 0 < normalPair p R U d :=
  (sub_pos.mpr (gap_small hs hd hp pl)).trans_le (normalPair_lower hs hd hp pl)

end FormalResearch.Discrete.Paths.Fan
