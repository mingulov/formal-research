import FormalResearch.Discrete.ClockCollisions

/-!
# Averaging over all tables, roles, IDs and phases

A worst-case estimate on the collision event suffices. Outside it,
`clean_rate` already includes the probability of satisfying every
window in every independent copy.
-/

noncomputable section
set_option synthInstance.maxSize 512
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {k r m : ℕ} (J : Type) [Fintype J] [AddCommGroup J]

theorem layout_rate (hr : r = k+3) (z : Layout (m+2) r (Role k))
    {p : Law Trice} (hp : Tuned m p) (q : ℕ) :
    (trials q k J p).av (fun T => (uniform (Layout (m+2) r J)).av (passRate T z)) ≤
      (clockFactor / 9^(r*(m+2)))^q + (r:ℝ)*(m+2)*(m+2)/Fintype.card J := by
  let c := (clockFactor / 9^(r*(m+2)))^q
  let bad (x : Layout (m+2) r J) := ¬ NoCollision x
  let b := uniform (Layout (m+2) r J)
  have e : ∀ x, (trials q k J p).av (fun T => passRate T z x) ≤ c + if bad x then 1 else 0 := by
    intro x
    by_cases h : NoCollision x
    · simp only [bad,h,not_true_eq_false,↓reduceIte,add_zero]
      exact clean_rate hr z h hp q
    have hc : 0 ≤ c := by unfold c; have := clockFactor_pos; positivity
    simp only [bad,h,not_false_eq_true,↓reduceIte]
    exact (Law.av_bound _ fun T => Law.mass_one _ _).trans (le_add_of_nonneg_left hc)
  rw [Law.av_comm _ _ (fun T => passRate T z)]
  refine (b.av_le e).trans ?_
  rw [Law.av_add,b.av_const]
  refine add_le_add le_rfl ?_
  have h := collision_bound J (m+2) r
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  apply b.av_congr
  intro x _
  by_cases hx : NoCollision x <;> simp only [bad,hx,not_true_eq_false,not_false_eq_true,↓reduceIte]

theorem clock_average (hr : r = k+3) {p : Law Trice} (hp : Tuned m p) (q : ℕ) :
    (trials q k J p).av (fun T =>
      (cycleHoms r m (graph T):ℝ) / (Fintype.card (Vertex k q J):ℝ)^((m+2)*r)) ≤
      (clockFactor / 9^(r*(m+2)))^q + (r:ℝ)*(m+2)*(m+2)/Fintype.card J := by
  simp_rw [labeled_rate hr]
  rw [Law.av_comm _ _ (fun T z => (uniform (Layout (m+2) r J)).av (passRate T z))]
  exact Law.av_bound _ (fun z => layout_rate J hr z hp q)

end FormalResearch.Discrete.Tight
