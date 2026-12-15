import FormalResearch.Discrete.StarNearProb

/-!
# The expected cost of a physical ordering

Integrate the seal and the return over disjoint banks of randomness.
A spoiled layout always keeps the unconditional phase bound.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


theorem scale_ratio (r n q : ℕ) (u v : ℝ) :
    (tax r ^ n * u) * ((v / 9^n)^q) = (tax r / (9:ℝ)^q)^n * (v^q * u) := by
  rw [div_pow,div_pow,← pow_mul,← pow_mul,Nat.mul_comm n]
  ring

abbrev Roll (k q : ℕ) (J : Type) := Atlas k J × Rules q k J

def draw (f : Frame k d e) (q : ℕ) (J : Type) [Fintype J] (p : Law Trice) :
    Law (Roll k q J) := (uniform (Atlas k J)).independent (trials f q J p)

def chartsRate [Fintype J] (x : Spot (m+2) r → J) (g : Role k ≃ Fin r)
    (w : Roll k q J) :=
  (if Sealed x g w.1 then (1:ℝ) else 0) *
    (uniform (Codes q (m+2) r)).mass (ReturnRun x g w.2)

variable [Fintype J] (f : Frame k d e) {p : Law Trice}

theorem chart_return (hr : r = k+3) (hp : Tuned m p) (q : ℕ)
    (x : Spot (m+2) r → J) (g : Role k ≃ Fin r) :
    (draw f q J p).av (chartsRate x g) ≤
      (tax r / 9^q)^(r*(m+2)) *
        ((clockFactor^d)^q + ((9:ℝ)^(r-1))^q * weightBad J (charge r) x) := by
  let a := uniform (Atlas k J)
  let t := trials f q J p
  let h (T : Rules q k J) := (uniform (Codes q (m+2) r)).mass (ReturnRun x g T)
  have he : (draw f q J p).av (chartsRate x g) = a.mass (Sealed x g) * t.av h := by
    rw [draw,Law.independent_av]
    change a.av (fun σ => t.av (fun T => (if Sealed x g σ then 1 else 0)*h T)) = _
    simp only [Law.av_scale]
    rw [mul_comm,Law.mass,← Law.av_scale]
    exact a.av_congr (fun σ _ => by by_cases e : Sealed x g σ <;> simp [e])
  have sn := a.mass_nonneg (Sealed x g)
  have vn : 0 ≤ t.av h := sum_nonneg fun T _ => mul_nonneg (t.nn T) (Law.mass_nonneg _ _)
  have B := sealed_cost hr (by omega) g x
  have P := tax_pos r
  have c := clockFactor_pos
  rw [he]
  by_cases z : faults J x = 0
  · have u : t.av h ≤ (clockFactor^d / 9^(r*(m+2)))^q :=
      near_repeat_bound f g (near_of_zero g z) hp q
    refine le_trans (mul_le_mul B u vn (sn.trans B)) ?_
    rw [scale_ratio,weightBad,z,pow_zero,mul_one,if_neg (by omega),mul_zero,add_zero]
  have u : t.av h ≤ ((9:ℝ)^(r-1)/9^(r*(m+2)))^q :=
    t.av_bound (fun T => fully_guarded g x T)
  refine le_trans (mul_le_mul B u vn (sn.trans B)) ?_
  rw [scale_ratio,weightBad,if_pos (by omega)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

end FormalResearch.Discrete.Tight.Star
