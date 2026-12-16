import FormalResearch.Discrete.StarProbability

/-!
# Independent copies with a shared hub and layout

Repeat the two-coordinate rule, not the role order or the IDs.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

abbrev Rules (q k : ℕ) (J : Type) := Fin q → Rule k J

variable [Fintype J] (f : Frame k d e)
variable {u : Fin (m+2) → Role k → J} {x : Layout (m+2) r J}

def trials (q : ℕ) (J : Type) [Fintype J] (p : Law Trice) : Law (Rules q k J) :=
  block (fun _ : Fin q => trial f J p)

theorem repeat_bound (loc : Role k ≃ Fin r) (hu : GoodIDs u) {p : Law Trice} (hp : Tuned m p)
    (q : ℕ) :
    (trials f q J p).av (fun T => (uniform (Codes q (m+2) r)).mass
      (fun Y => ∀ t, Consistent loc u (T t) (Y t))) ≤ (clockFactor^d / 9^(r*(m+2)))^q := by
  let g (t : Fin q) := trialChance loc u
  have e (T : Rules q k J) : (uniform (Codes q (m+2) r)).mass
      (fun Y => ∀ t, Consistent loc u (T t) (Y t)) = ∏ t, g t (T t) := by
    rw [← block_uniform,block_mass]
    rfl
  simp_rw [e]
  rw [trials,block_av]
  simp only [g,prod_const,card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ _ (one_copy f loc hu hp)
  exact sum_nonneg fun x _ => mul_nonneg ((trial f J p).nn x) (Law.mass_nonneg _ _)

theorem clean_rate (hr : r = k+3) (z : Layout (m+2) r (Role k))
    (hx : NoCollision x) {p : Law Trice} (hp : Tuned m p) (q : ℕ) :
    (trials f q J p).av (fun T => passRate T z x) ≤ (clockFactor^d / 9^(r*(m+2)))^q := by
  by_cases e : ∃ loc, Positioned loc z
  · obtain ⟨loc,hz⟩ := e
    have hu : GoodIDs (byRole loc x) := fun a => hx (loc a)
    refine le_trans ?_ (repeat_bound f loc hu hp q)
    exact Law.av_le _ fun T => Law.mass_le _ fun Y h => Pass.consistent hz h
  have a : ∀ T : Rules q k J, passRate T z x = 0 := by
    intro T
    exact Law.mass_empty _ fun Y h => e (Pass.positioned hr h)
  simp_rw [a,Law.av_const]
  have := clockFactor_pos
  positivity

end FormalResearch.Discrete.Tight.Star
