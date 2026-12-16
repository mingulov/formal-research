import FormalResearch.Discrete.PackedBatch

/-!
# Repeating whole batches, not individual coordinates

The packing correlates rows within each batch. Average the
entire batch jointly, using independence only between batches.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


def grid (s t : ℕ) : Fin (s*t) ≃ Fin t × Fin s :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

variable (f : LayoutOf k s)

def arrange (x : Fin t → Batch s J) : Rules (s*t) k J :=
  fun i => wire f (x (grid s t i).1) (grid s t i).2

def packs (t : ℕ) (J : Type) [Fintype J] (p : Law Trice) : Law (Rules (s*t) k J) :=
  (block (fun _ : Fin t => batchLaw s J p)).map (arrange f)

theorem rearrange_mass (x : Spot (m+2) r → J) (g : Role k ≃ Fin r)
    (b : Fin t → Batch s J) :
    (uniform (Codes (s*t) (m+2) r)).mass (ReturnRun x g (arrange f b)) =
      ∏ a, (uniform (Codes s (m+2) r)).mass
        (BatchRun f g (byRole g (rows x)) (b a)) := by
  let u := byRole g (rows x)
  let v (z : Fin t × Fin s) :=
    (uniform (Phases (m+2) r)).mass (Consistent g u (wire f (b z.1) z.2))
  have eq (a : Fin t) : (uniform (Codes s (m+2) r)).mass (BatchRun f g u (b a)) =
      ∏ i : Fin s, v (a,i) := by
    unfold BatchRun
    rw [← block_uniform,block_mass]
  change _ = ∏ a, (uniform (Codes s (m+2) r)).mass (BatchRun f g u (b a))
  simp_rw [eq]
  unfold ReturnRun
  rw [← block_uniform,block_mass]
  have z := Equiv.prod_comp (grid s t) v
  rw [Fintype.prod_prod_type] at z
  exact z

theorem packed_gain (hr : r = s+1) (t : ℕ) (J : Type) [Fintype J] {p : Law Trice}
    (hp : Tuned m p) : Gain r m (r-2) (packs f t J p) := by
  intro x g hc
  let u := byRole g (rows x)
  let v (_ : Fin t) (b : Batch s J) := (uniform (Codes s (m+2) r)).mass (BatchRun f g u b)
  rw [packs,Law.av_map]
  simp_rw [rearrange_mass]
  rw [block_av _ v]
  simp only [v,prod_const,card_univ,Fintype.card_fin,pow_mul _ s t]
  apply pow_le_pow_left₀ _ (batch_rate f g hr (near_of_zero g hc) hp)
  exact sum_nonneg fun x _ => mul_nonneg ((batchLaw s J p).nn x) (Law.mass_nonneg _ _)

end FormalResearch.Discrete.Tight.Packed
