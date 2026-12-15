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


/-- Any law of q phase rules admitting the indicated clean-layout rate.
The rules need not be independent between coordinates. -/
def Gain (r m d : ℕ) (t : Law (Rules q k J)) :=
  ∀ (x : Spot (m+2) r → J) (g : Role k ≃ Fin r), faults J x = 0 →
    t.av (fun T => (uniform (Codes q (m+2) r)).mass (ReturnRun x g T)) ≤
      (clockFactor^d / 9^(r*(m+2)))^q

def withAtlas (t : Law (Rules q k J)) := (uniform (Atlas k J)).independent t

theorem star_gain (hp : Tuned m p) (q : ℕ) (J : Type) [Fintype J] (r : ℕ) :
    Gain r m d (trials f q J p) :=
  fun _ g z => near_repeat_bound f g (near_of_zero g z) hp q

/-- A direct allowance for the full collection of q rules. No
factorization over ternary components is required. -/
def Budget (r m : ℕ) (v : ℝ) (t : Law (Rules q k J)) :=
  0 ≤ v ∧ ∀ (x : Spot (m+2) r → J) (g : Role k ≃ Fin r), faults J x = 0 →
    t.av (fun T => (uniform (Codes q (m+2) r)).mass (ReturnRun x g T)) ≤
      v / (9^(r*(m+2)))^q

theorem gain_budget {t : Law (Rules q k J)} (gain : Gain r m d t) :
    Budget r m ((clockFactor^d)^q) t := by
  have P := clockFactor_pos
  refine ⟨by positivity,fun x g h => ?_⟩
  simpa only [div_pow] using gain x g h

theorem chart_budget {v : ℝ} (hr : r = k+3) {t : Law (Rules q k J)} (gain : Budget r m v t)
    (x : Spot (m+2) r → J) (g : Role k ≃ Fin r) :
    (withAtlas t).av (chartsRate x g) ≤
      (tax r / 9^q)^(r*(m+2)) *
        (v + ((9:ℝ)^(r-1))^q * weightBad J (charge r) x) := by
  let a := uniform (Atlas k J)
  let h (T : Rules q k J) := (uniform (Codes q (m+2) r)).mass (ReturnRun x g T)
  have he : (withAtlas t).av (chartsRate x g) = a.mass (Sealed x g) * t.av h := by
    rw [withAtlas,Law.independent_av]
    change a.av (fun σ => t.av (fun T => (if Sealed x g σ then 1 else 0)*h T)) = _
    simp only [Law.av_scale]
    rw [mul_comm,Law.mass,← Law.av_scale]
    exact a.av_congr (fun σ _ => by by_cases e : Sealed x g σ <;> simp [e])
  have sn := a.mass_nonneg (Sealed x g)
  have vn : 0 ≤ t.av h := sum_nonneg fun T _ => mul_nonneg (t.nn T) (Law.mass_nonneg _ _)
  have B := sealed_cost hr (by omega) g x
  have P := tax_pos r
  have c := gain.1
  rw [he]
  by_cases z : faults J x = 0
  · have u : t.av h ≤ v / (9^(r*(m+2)))^q :=
      gain.2 x g z
    refine le_trans (mul_le_mul B u vn (sn.trans B)) ?_
    rw [weightBad,z,pow_zero,mul_one,if_neg (by omega),mul_zero,add_zero,
      div_pow,← pow_mul,← pow_mul,Nat.mul_comm q]
    exact le_of_eq (by ring)
  have u : t.av h ≤ ((9:ℝ)^(r-1)/9^(r*(m+2)))^q :=
    t.av_bound (fun T => fully_guarded g x T)
  refine le_trans (mul_le_mul B u vn (sn.trans B)) ?_
  rw [scale_ratio,weightBad,if_pos (by omega)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem chart_gain (hr : r = k+3) {t : Law (Rules q k J)} (gain : Gain r m d t)
    (x : Spot (m+2) r → J) (g : Role k ≃ Fin r) :
    (withAtlas t).av (chartsRate x g) ≤
      (tax r / 9^q)^(r*(m+2)) *
        ((clockFactor^d)^q + ((9:ℝ)^(r-1))^q * weightBad J (charge r) x) :=
  chart_budget hr (gain_budget gain) x g

theorem chart_return (hr : r = k+3) (hp : Tuned m p) (q : ℕ)
    (x : Spot (m+2) r → J) (g : Role k ≃ Fin r) :
    (draw f q J p).av (chartsRate x g) ≤
      (tax r / 9^q)^(r*(m+2)) *
        ((clockFactor^d)^q + ((9:ℝ)^(r-1))^q * weightBad J (charge r) x) :=
  chart_gain hr (star_gain f hp q J r) x g

end FormalResearch.Discrete.Tight.Star
