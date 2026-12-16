import FormalResearch.Discrete.ClockPhases
import FormalResearch.Discrete.ClockFactor

/-!
# One copy of the construction

Expect over the table entries and over the phase variables of the
labelled pattern. The masks contribute 3^(-(2k+3)), the phases at
most 9^(r−1−rℓ). With r=k+3 the surplus factor is precisely three.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {k r m : ℕ} {J : Type} [Fintype J] {loc : Role k ≃ Fin r}
variable {u : Fin (m+2) → Role k → J}

def trial (k : ℕ) (J : Type) [Fintype J] (p : Law Trice) : Law (Tables k J) :=
  (block (fun _ : J × J × J => p)).independent (uniform (Masks k J))

def trialChance (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J)
    (T : Tables k J) :=
  (uniform (Phases (m+2) r)).mass (Consistent loc u T)

theorem chance_cap (loc : Role k ≃ Fin r) (hu : GoodIDs u) (B : TripleTable J) :
    (uniform (Masks k J)).av (fun M => trialChance loc u (B,M)) ≤
      ((9:ℝ)^(r-1)/9^(r*(m+2))) * (3^(2*k+3):ℝ)⁻¹ *
        (if ∑ t, B (triggerKey loc u t) = 0 then 1 else 0) := by
  let p := uniform (Masks k J)
  let c := (9:ℝ)^(r-1)/9^(r*(m+2))
  by_cases e : ∑ t, B (triggerKey loc u t) = 0
  · rw [if_pos e,mul_one]
    have eq : p.mass (fun M => output loc u M = required loc u B) = (3^(2*k+3):ℝ)⁻¹ := by
      have g := (p.map (output loc u)).mass_single (required loc u B)
      rw [Law.mass_map,mask_uniform _ (by omega) hu] at g
      simpa only [uniform,slots_card,Nat.cast_pow,Nat.cast_ofNat] using g
    rw [← eq,Law.mass,← Law.av_scale]
    apply p.av_le
    intro M
    by_cases h : output loc u M = required loc u B
    · simp only [h,↓reduceIte,mul_one]
      exact phase_cap _ _ _
    simp only [if_neg h,mul_zero]
    exact (Law.mass_empty _ (A:=Consistent loc u (B,M))
      (fun _ hy => h (forced hy.no_changes).1)).le
  rw [if_neg e,mul_zero]
  apply p.av_bound
  intro M
  exact (Law.mass_empty _ (A:=Consistent loc u (B,M))
    (fun _ hy => e (forced hy.no_changes).2)).le

theorem role_size (loc : Role k ≃ Fin r) : r = k+3 := by
  have e := Fintype.card_congr loc
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at e
  omega

theorem scale_factor (loc : Role k ≃ Fin r) (m : ℕ) :
    ((9:ℝ)^(r-1)/9^(r*(m+2))) * (3^(2*k+3):ℝ)⁻¹ = 3/9^(r*(m+2)) := by
  have e : (9:ℝ)^(r-1) = 3 * 3^(2*k+3) := by
    rw [show (9:ℝ) = 3^2 by norm_num,← pow_mul,
      show 2*(r-1) = 2*k+3+1 by have := role_size loc; omega,pow_succ,mul_comm]
  rw [e]
  field_simp

def Tuned (m : ℕ) (p : Law Trice) :=
  3*(block (fun _ : Fin 3 × Fin (m+2) => p)).mass (fun x => ∑ i, x i = 0) ≤ clockFactor

theorem tune (m : ℕ) : ∃ p, Tuned m p :=
  clock_choice _ (by simp [Fintype.card_prod]; omega)

theorem one_copy (loc : Role k ≃ Fin r) (hu : GoodIDs u) {p : Law Trice} (hp : Tuned m p) :
    (trial k J p).av (trialChance loc u) ≤ clockFactor / 9^(r*(m+2)) := by
  let b := block (fun _ : J × J × J => p)
  rw [trial,Law.independent_av]
  refine (b.av_le (fun B => chance_cap loc hu B)).trans ?_
  rw [scale_factor loc,Law.av_scale]
  let a := fun x : Fin 3 × Fin (m+2) → Trice => ∑ t, x t = 0
  have v := b.mass_map (fun x i => x (triggerKey loc u i)) a
  rw [block_restrict p _ (trigger_distinct loc (by omega) hu)] at v
  have bound : 3*b.mass (fun B => ∑ t, B (triggerKey loc u t) = 0) ≤ clockFactor := by
    rw [← show _ = b.mass (fun B => ∑ t, B (triggerKey loc u t) = 0) from v]
    exact hp
  have e : b.av (fun B => if ∑ t, B (triggerKey loc u t) = 0 then 1 else 0) =
      b.mass (fun B => ∑ t, B (triggerKey loc u t) = 0) := by
    apply b.av_congr
    intro B _
    by_cases h : ∑ t, B (triggerKey loc u t) = 0 <;> simp only [h,↓reduceIte]
  rw [e]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right bound (by positivity)

end FormalResearch.Discrete.Tight
