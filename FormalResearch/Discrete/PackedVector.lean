import FormalResearch.Discrete.PackedLayer

/-!
# Full phase cost for a vector-valued return law

A single correlated block suffices. No product assumption about
the trigger coordinates is used when charging the phase cost.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable (f : LayoutOf k s)

def joinLayers (X : VectorBatch s t J) : Rules (s*t) k J :=
  arrange f (fun i => (splitLayer X.1 i,splitLayer X.2 i))

def vectorLaw (J : Type) [Fintype J] (p : Law (Signal t)) : Law (Rules (s*t) k J) :=
  (bothLaw s J p).map (joinLayers f)

theorem vector_cap (x : Spot (m+2) r → J) (g : Role k ≃ Fin r) (X : VectorBatch s t J) :
    (uniform (Codes (s*t) (m+2) r)).mass (ReturnRun x g (joinLayers f X)) ≤
      ((9:ℝ)^(r-1)/9^(r*(m+2)))^(s*t) *
        (if DoubleClear f g (byRole g (rows x)) X then 1 else 0) := by
  let u := byRole g (rows x)
  let A (i : Fin t) : Batch s J := (splitLayer X.1 i,splitLayer X.2 i)
  rw [joinLayers,rearrange_mass]
  by_cases a : DoubleClear f g (byRole g (rows x)) X
  · rw [if_pos a,mul_one,pow_mul]
    conv_rhs => rw [← Fintype.card_fin t,← card_univ,← prod_const]
    apply prod_le_prod (fun _ _ => Law.mass_nonneg _ _)
    intro i _
    have H := batch_cap f g u (A i)
    rw [if_pos (show Both f g u (A i) from ⟨a.1 i,a.2 i⟩),mul_one] at H
    exact H
  rw [if_neg a,mul_zero]
  have b : ¬ ∀ i, Both f g u (A i) := fun h =>
    a ⟨fun i => (h i).1,fun i => (h i).2⟩
  obtain ⟨i,hi⟩ := not_forall.mp b
  refine le_of_eq (prod_eq_zero (mem_univ i) ?_)
  exact Law.mass_empty _ (fun _ h => hi (both_forced f g h))

theorem vector_budget (hr : r = s+1) (J : Type) [Fintype J] {p : Law (Signal t)}
    {v : ℝ} (hv : volume (m+2) p ≤ v) :
    Budget r m (v^((r-2)*s)) (vectorLaw f J p) := by
  have P := volume_nonneg (m+2) p
  refine ⟨pow_nonneg (P.trans hv) _,?_⟩
  intro x g hc
  let u := byRole g (rows x)
  let D := bothLaw s J p
  rw [vectorLaw,Law.av_map]
  refine (D.av_le (vector_cap f x g)).trans ?_
  rw [Law.av_scale]
  change ((9:ℝ)^(r-1)/9^(r*(m+2)))^(s*t) * D.mass (DoubleClear f g u) ≤ _
  rw [div_pow,div_mul_eq_mul_div,← pow_mul (9:ℝ) (r-1),
    show (r-1)*(s*t) = s*s*t by rw [show r-1 = s by omega,← mul_assoc],← gain_count hr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have z := joint_price_two f g (near_of_zero g hc) p
  exact z.trans_le (pow_le_pow_left₀ P hv _)

end FormalResearch.Discrete.Tight.Packed
