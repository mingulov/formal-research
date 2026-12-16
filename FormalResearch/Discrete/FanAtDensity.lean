import FormalResearch.Discrete.FanMixed

/-!
# Rectangle price at a prescribed density

The upper bound uses one sampler for all pins. In the lower bound
the test instances have exactly, not asymptotically, this density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {A : Pattern 2 I E} {U J : Finset I}

def optimumAt (A : Pattern 2 I E) (P : ℝ) := sInf {C : ℝ | AtDensity A P C}

theorem density_upper (r : Rectangle A U J) (hs : 2 ≤ U.card) (hd : 2 ≤ J.card)
    (hp : 0 < P) (pl : P < 1) : AtDensity A P (capAt U.card J.card P) := by
  intro V _ p R e
  subst P
  refine ⟨samplerPair U hd hp,pair_supported hs hp pl r hd,?_⟩
  intro T a
  rw [capAt,le_inv_mul_iff₀ (sub_pos.mpr (gap_small hs hd hp pl)),Paths.price,
    Fin.sum_univ_two,rect_left r,rect_right r]
  rcases Nat.eq_zero_or_pos (T 0 ∩ J).card with z|n
  · rw [z,Nat.mul_zero,zero_add]
    exact pair_left hs hd hp pl T a z
  exact pair_right hs hd hp pl T a n

theorem optimumAt_le {C : ℝ} (h : AtDensity A P C) (hp : 0 < P) (pl : P ≤ 1) :
    optimumAt A P ≤ C := csInf_le ⟨1,fun _ g => at_least_one g hp pl⟩ h

theorem rectangular_cost (r : Rectangle A U J) (hs : 2 ≤ U.card) (hd : 2 ≤ J.card)
    (hp : 0 < P) (pl : P < 1) :
    max 1 ((1-P)*J.card / (log J.card - U.card*log P + (1-P))) ≤ optimumAt A P ∧
    optimumAt A P ≤ min (loss J.card) (capAt U.card J.card P) := by
  have a : AtDensity A P (loss J.card) := at_density (rect_upper r hd) hp
  have b : AtDensity A P (capAt U.card J.card P) := density_upper r hs hd hp pl
  refine ⟨le_csInf ⟨_,a⟩ ?_,le_min (optimumAt_le a hp pl.le) (optimumAt_le b hp pl.le)⟩
  intro C h
  change AtDensity A P C at h
  have z : Repeats A U J := fun j hj => by rw [r.2.2,if_pos hj]
  have f := repeated_log_at h z (by omega) hd hp pl
  have q := log_pos (by exact_mod_cast (show 1 < J.card by omega) : (1:ℝ) < J.card)
  have w := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg U.card) (Real.log_neg hp pl).le
  refine max_le (at_least_one h hp pl.le) ?_
  rw [div_le_iff₀ (by linarith),mul_comm]
  exact f

theorem biclique_cost (hs : 2 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    max 1 ((1-P)*d / (log d - s*log P + (1-P))) ≤ optimumAt (biclique s d) P ∧
    optimumAt (biclique s d) P ≤ min (loss d) (capAt s d P) := by
  obtain ⟨U,J,r,u,j⟩ := biclique_spec (by omega : 1 ≤ s) hd
  simpa only [u,j] using rectangular_cost r (by omega) (by omega) hp pl

end FormalResearch.Discrete.Paths.Fan
