import FormalResearch.Discrete.StarToned

/-!
# Rarity of repeated IDs after phase accounting

The phase cap does not need distinct IDs. Keeping that factor on the
bad layouts avoids an exponential-in-length ID alphabet.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable [Fintype J] {W : Type} [Readout W k J]

theorem any_pass (hr : r = k+3) (z : Layout (m+2) r (Role k)) (x : Layout (m+2) r J)
    (T : Fin q → W) :
    passRate T z x ≤ ((9:ℝ)^(r-1)/9^(r*(m+2)))^q := by
  by_cases a : ∃ loc, Positioned loc z
  · obtain ⟨loc,hz⟩ := a
    refine le_trans (Law.mass_le _ (fun Y h => Pass.consistent hz h)) ?_
    rw [← block_uniform,block_mass]
    refine le_trans (prod_le_prod (fun i _ => Law.mass_nonneg _ _) (fun i _ => phase_cap _ _ _)) ?_
    simp [div_pow]
  rw [passRate,Law.mass_empty _ (fun Y h => a (Pass.positioned hr h))]
  positivity

variable (f : Frame k d e) (J : Type) [Fintype J] [AddCommGroup J]

theorem guarded_layout (hr : r = k+3) (z : Layout (m+2) r (Role k))
    {p : Law Trice} (hp : Tuned m p) (q : ℕ)
    (ids : (r:ℝ)*(m+2)*(m+2)*((9:ℝ)^(r-1))^q ≤ Fintype.card J*(clockFactor^d)^q) :
    (trials f q J p).av (fun T => (uniform (Layout (m+2) r J)).av (passRate T z)) ≤
      2*(clockFactor^d / 9^(r*(m+2)))^q := by
  let c := (clockFactor^d / 9^(r*(m+2)))^q
  let a := ((9:ℝ)^(r-1)/9^(r*(m+2)))^q
  let bad (x : Layout (m+2) r J) := ¬ NoCollision x
  let b := uniform (Layout (m+2) r J)
  have e : ∀ x, (trials f q J p).av (fun T => passRate T z x) ≤ c + a*(if bad x then 1 else 0) := by
    intro x
    by_cases h : NoCollision x
    · simp only [bad,h,not_true_eq_false,↓reduceIte,mul_zero,add_zero]
      exact clean_rate f hr z h hp q
    have hc : 0 ≤ c := by unfold c; have := clockFactor_pos; positivity
    simp only [bad,h,not_false_eq_true,↓reduceIte,mul_one]
    exact (Law.av_bound _ fun T => any_pass hr z x T).trans (le_add_of_nonneg_left hc)
  rw [Law.av_comm _ _ (fun T => passRate T z)]
  refine (b.av_le e).trans ?_
  rw [Law.av_add,b.av_const,Law.av_scale,two_mul]
  refine add_le_add le_rfl ?_
  have h := collision_bound J (m+2) r
  push_cast at h
  have bnd : b.av (fun x => if bad x then 1 else 0) ≤
      (r:ℝ)*(m+2)*(m+2)/Fintype.card J := by
    refine le_trans (le_of_eq ?_) h
    apply b.av_congr
    intro x _
    by_cases hx : NoCollision x <;> simp only [bad,hx,not_true_eq_false,not_false_eq_true,↓reduceIte]
  refine (mul_le_mul_of_nonneg_left bnd (show 0 ≤ a by unfold a; positivity)).trans ?_
  unfold a
  rw [div_pow,div_pow]
  field_simp
  linarith only [ids]

end FormalResearch.Discrete.Tight.Star
