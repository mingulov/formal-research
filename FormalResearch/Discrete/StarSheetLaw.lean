import FormalResearch.Discrete.StarFixed

/-!
# Mean densities for the common finite law

For fixed copy count, the ID multiplier is independent of the
cycle length. The edge and cycle estimates must hold for the same law.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable [Fintype J] [Nonempty J] (f : Frame k d e)

def graphAt (w : Roll k q J) := sheet w.1 w.2

theorem edge_expectation (hr : r = k+3) (t : Law (Rules q k J)) :
    (1-(r:ℝ)*r/Fintype.card J)*(tax r/9^q) ≤
      (withAtlas t).av (fun w => edgeD r (graphAt w)) := by
  let h (σ : Atlas k J) (T : Rules q k J) := edgeD r (sheet σ T)
  rw [withAtlas,Law.independent_av]
  change _ ≤ (uniform (Atlas k J)).av (fun x => t.av (h x))
  rw [Law.av_comm _ _ h]
  rw [← t.av_const ((1-(r:ℝ)*r/Fintype.card J)*(tax r/9^q))]
  exact t.av_le (fun T => sheet_mean hr T)

theorem cycle_budget {v : ℝ} (hr : r = k+3) {t : Law (Rules q k J)}
    (gain : Budget r m v t)
    (tail : (uniform (Spot (m+2) r → J)).av (weightBad J (charge r)) ≤
      v / ((9:ℝ)^(r-1))^q) :
    (withAtlas t).av (fun w => cycleD r m (graphAt w)) ≤
      2 * r.factorial * v * (tax r/9^q)^(r*(m+2)) := by
  let a := withAtlas t
  let u := uniform (Spot (m+2) r → J)
  have h (w : Roll k q J) : cycleD r m (graphAt w) = u.av (fun x => rollout x w) :=
    cycle_mean hr m _ _
  simp_rw [h]
  rw [Law.av_comm _ _ (fun w x => rollout x w)]
  refine (u.av_le (fixed_budget hr gain)).trans ?_
  rw [Law.av_scale,Law.av_scale,Law.av_add,Law.av_const,Law.av_scale]
  have z := (le_div_iff₀ (by positivity)).mp tail
  rw [mul_comm] at z
  have P := tax_pos r
  calc
    _ ≤ r.factorial * ((tax r/9^q)^(r*(m+2)) * (v + v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right z _)
        (by positivity)) (by positivity)
    _ = _ := by ring

theorem cycle_expectation (hr : r = k+3) {t : Law (Rules q k J)}
    (gain : Gain r m d t)
    (tail : (uniform (Spot (m+2) r → J)).av (weightBad J (charge r)) ≤
      (clockFactor^d)^q / ((9:ℝ)^(r-1))^q) :
    (withAtlas t).av (fun w => cycleD r m (graphAt w)) ≤
      2 * r.factorial * (clockFactor^d)^q * (tax r/9^q)^(r*(m+2)) :=
  cycle_budget hr (gain_budget gain) tail

theorem mean_edges (hr : r = k+3) (q : ℕ) (p : Law Trice) :
    (1-(r:ℝ)*r/Fintype.card J)*(tax r/9^q) ≤
      (draw f q J p).av (fun w => edgeD r (graphAt w)) :=
  edge_expectation hr (trials f q J p)

theorem mean_cycles (hr : r = k+3) {p : Law Trice} (hp : Tuned m p) (q : ℕ)
    (tail : (uniform (Spot (m+2) r → J)).av (weightBad J (charge r)) ≤
      (clockFactor^d)^q / ((9:ℝ)^(r-1))^q) :
    (draw f q J p).av (fun w => cycleD r m (graphAt w)) ≤
      2 * r.factorial * (clockFactor^d)^q * (tax r/9^q)^(r*(m+2)) :=
  cycle_expectation hr (star_gain f hp q J r) tail

end FormalResearch.Discrete.Tight.Star
