import FormalResearch.Discrete.StarCopies

/-!
# From the shared hub to finite simple host bounds

Average over all assignments, including collisions, after fixing the frame.
This comparison uses the supremum over actual simple hosts.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

variable (f : Frame k d e) (J : Type) [Fintype J] [AddCommGroup J]

theorem layout_rate (hr : r = k+3) (z : Layout (m+2) r (Role k))
    {p : Law Trice} (hp : Tuned m p) (q : ℕ) :
    (trials f q J p).av (fun T => (uniform (Layout (m+2) r J)).av (passRate T z)) ≤
      (clockFactor^d / 9^(r*(m+2)))^q + (r:ℝ)*(m+2)*(m+2)/Fintype.card J := by
  let c := (clockFactor^d / 9^(r*(m+2)))^q
  let bad (x : Layout (m+2) r J) := ¬ NoCollision x
  let b := uniform (Layout (m+2) r J)
  have e : ∀ x, (trials f q J p).av (fun T => passRate T z x) ≤ c + if bad x then 1 else 0 := by
    intro x
    by_cases h : NoCollision x
    · simp only [bad,h,not_true_eq_false,↓reduceIte,add_zero]
      exact clean_rate f hr z h hp q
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
    (trials f q J p).av (fun T =>
      (cycleHoms r m (graph T):ℝ) / (Fintype.card (Vertex k q J):ℝ)^((m+2)*r)) ≤
      (clockFactor^d / 9^(r*(m+2)))^q + (r:ℝ)*(m+2)*(m+2)/Fintype.card J := by
  simp_rw [labeled_rate hr]
  rw [Law.av_comm _ _ (fun T z => (uniform (Layout (m+2) r J)).av (passRate T z))]
  exact Law.av_bound _ (fun z => layout_rate f J hr z hp q)

include f in
theorem finite_clock
    (loc : Role k ≃ Fin r) (m q : ℕ) :
    (1 / ((r:ℝ)^r * 9^q)) ^ sidorenko r m ≤
      (clockFactor^d / 9^(r*(m+2)))^q + (r:ℝ)*(m+2)*(m+2)/Fintype.card J := by
  obtain ⟨p,hp⟩ := tune m
  have hr := role_size loc
  have rr : 2 ≤ r := by omega
  have h : ∀ T : Rules q k J,
      (1 / ((r:ℝ)^r * 9^q)) ^ sidorenko r m ≤ cycleD r m (graph T) := by
    intro T
    have hg : ∀ S ∈ graph T, S.card = r := by rw [hr]; exact graph_uniform T
    have d : 1 / ((r:ℝ)^r * 9^q) ≤ edgeD r (graph T) := by
      rw [edgeD,← ordered_card hg]
      exact edge_density loc T
    have v : 0 < 1 / ((r:ℝ)^r * 9^q) := by positivity
    exact (Real.rpow_le_rpow v.le d (sidorenko_nonneg _ _)).trans
      (sidorenko_forall hg rr (v.trans_le d) m)
  have e := (trials f q J p).av_le h
  rw [Law.av_const] at e
  exact e.trans (clock_average f J hr hp q)

end FormalResearch.Discrete.Tight.Star
