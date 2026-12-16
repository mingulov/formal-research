import FormalResearch.Discrete.PackedSignals

/-!
# Converting scalar costs to the two-coordinate edge price

Two independent blocks on s=r−1 coordinates yield s(s−1) clocks.
The per-coordinate gain is therefore κ^(r−2).
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable (f : LayoutOf k s) (loc : Role k ≃ Fin r) {u : Fin (m+2) → Role k → J}

def wire (x : Batch s J) (i : Fin s) : Rule k J :=
  pairUp (row f x.1.1 x.1.2.1 x.1.2.2 i) (row f x.2.1 x.2.2.1 x.2.2.2 i)

def BatchRun (f : LayoutOf k s) (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J)
    (x : Batch s J) (Y : Codes s (m+2) r) := ∀ i, Consistent loc u (wire f x i) (Y i)

theorem both_forced {b : Batch s J} {Y : Codes s (m+2) r} (h : BatchRun f loc u b Y) :
    Both f loc u b := by
  have pair (i j : Fin s) := turn_zero (h i) (atLeaf f j)
  simp only [wire,delta_duo] at pair
  exact ⟨force_all f loc u (fun i j => congrArg Prod.fst (pair i j)),
    force_all f loc u (fun i j => congrArg Prod.snd (pair i j))⟩

theorem batch_cap (u : Fin (m+2) → Role k → J) (x : Batch s J) :
    (uniform (Codes s (m+2) r)).mass (BatchRun f loc u x) ≤
      ((9:ℝ)^(r-1)/9^(r*(m+2)))^s * (if Both f loc u x then 1 else 0) := by
  by_cases a : Both f loc u x
  · rw [if_pos a,mul_one]
    unfold BatchRun
    rw [← block_uniform,block_mass]
    refine le_trans (prod_le_prod (fun j _ => Law.mass_nonneg _ _) (fun j _ => phase_cap _ _ _)) ?_
    simp [div_pow]
  rw [if_neg a,mul_zero]
  exact (Law.mass_empty _ (fun Y h => a (both_forced f loc h))).le

theorem gain_count (hr : r = s+1) : 2*count s = (r-2)*s := by
  have a := total_slots s
  rw [show r-2 = s-1 by omega,Nat.sub_mul,one_mul]
  omega

theorem batch_rate [Fintype J] (hr : r = s+1) (hu : LocallyClean u)
    {p : Law Trice} (hp : Tuned m p) :
    (batchLaw s J p).av (fun x => (uniform (Codes s (m+2) r)).mass (BatchRun f loc u x)) ≤
      (clockFactor^(r-2)/9^(r*(m+2)))^s := by
  let a := batchLaw s J p
  refine (a.av_le (batch_cap f loc u)).trans ?_
  rw [Law.av_scale]
  have eq : a.av (fun x => if Both f loc u x then 1 else 0) = a.mass (Both f loc u) := by
    apply a.av_congr
    intro x _
    by_cases h : Both f loc u x <;> simp only [h,↓reduceIte]
  rw [eq,div_pow,div_pow,div_mul_eq_mul_div,← pow_mul (9:ℝ) (r-1),
    show r-1 = s by omega,← pow_mul clockFactor,← gain_count hr]
  exact div_le_div_of_nonneg_right (batch_bound f loc hu hp) (by positivity)

end FormalResearch.Discrete.Tight.Packed
