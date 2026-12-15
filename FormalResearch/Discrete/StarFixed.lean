import FormalResearch.Discrete.StarChartRate

/-!
# Summing over the compatible orders

First fix all physical IDs. The chart and mask terms retain the
same base edge cost even when remote IDs repeat.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable [Fintype J] (f : Frame k d e)

def rollout (x : Spot (m+2) r → J) (w : Roll k q J) :=
  (uniform (Codes q (m+2) r)).mass
    (fun Y => Windows (ordered r (sheet w.1 w.2)) m (attach x Y))

theorem all_orders (hr : r = k+3) (x : Spot (m+2) r → J) (w : Roll k q J) :
    rollout x w ≤ ∑ g, chartsRate x g w := by
  let y := uniform (Codes q (m+2) r)
  let A (g : Role k ≃ Fin r) (Y : Codes q (m+2) r) := Sealed x g w.1 ∧ ReturnRun x g w.2 Y
  have b : rollout x w ≤ y.mass (fun Y => ∃ g, A g Y) :=
    y.mass_le (fun Y h => required hr x Y h)
  refine b.trans ((y.mass_any A).trans (sum_le_sum (fun g _ => ?_)))
  rw [chartsRate]
  by_cases z : Sealed x g w.1
  · rw [if_pos z,one_mul]
    exact y.mass_le (fun _ h => h.2)
  rw [if_neg z,zero_mul]
  exact (y.mass_empty (fun _ h => z h.1)).le

theorem fixed_budget {v : ℝ} (hr : r = k+3) {t : Law (Rules q k J)} (gain : Budget r m v t)
    (x : Spot (m+2) r → J) :
    (withAtlas t).av (rollout x) ≤
      r.factorial * ((tax r / 9^q)^(r*(m+2)) *
        (v + ((9:ℝ)^(r-1))^q * weightBad J (charge r) x)) := by
  let a := withAtlas t
  have eq : a.av (fun w => ∑ g, chartsRate x g w) = ∑ g, a.av (chartsRate x g) := by
    simp only [Law.av,mul_sum]
    rw [sum_comm]
  refine (a.av_le (all_orders hr x)).trans (eq.trans_le ?_)
  refine (sum_le_sum (fun g _ => chart_budget hr gain x g)).trans_eq ?_
  rw [sum_const,card_univ,loc_card hr,nsmul_eq_mul]

theorem fixed_gain (hr : r = k+3) {t : Law (Rules q k J)} (gain : Gain r m d t)
    (x : Spot (m+2) r → J) :
    (withAtlas t).av (rollout x) ≤
      r.factorial * ((tax r / 9^q)^(r*(m+2)) *
        ((clockFactor^d)^q + ((9:ℝ)^(r-1))^q * weightBad J (charge r) x)) :=
  fixed_budget hr (gain_budget gain) x

theorem fixed_ids (hr : r = k+3) {p : Law Trice} (hp : Tuned m p) (q : ℕ)
    (x : Spot (m+2) r → J) :
    (draw f q J p).av (rollout x) ≤
      r.factorial * ((tax r / 9^q)^(r*(m+2)) *
        ((clockFactor^d)^q + ((9:ℝ)^(r-1))^q * weightBad J (charge r) x)) :=
  fixed_gain hr (star_gain f hp q J r) x

end FormalResearch.Discrete.Tight.Star
