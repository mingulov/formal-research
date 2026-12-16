import FormalResearch.Discrete.PackedDense

/-!
# Packed lower exponent for simple tight cycles

A dense finite violation exists below every strict threshold, so the
supremum is at least the endpoint. Attainment is not needed.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


theorem lower_excess (hr : 3 ≤ r) (hl : 2 ≤ l) :
    ((r:ℝ)-2)*clockExcess ≤ sidorenko r (l-2) - (r:ℝ)*l := by
  have h : 0 ≤ sidorenko r (l-2) - (r:ℝ)*l :=
    (mul_nonneg (by positivity) clockExcess_pos.le).trans (Star.excess_at_length hr hl).1
  by_contra! e
  obtain ⟨p,hp,K,_,all⟩ := dense hr h e
  obtain ⟨W,_,_,G,hg,_,gp,_,_,b⟩ := all l hl
  rw [add_sub_cancel] at b
  exact b.not_ge (sidorenko_forall hg (by omega) (hp.trans_le gp) _)

theorem packed_excess (hr : 3 ≤ r) (hl : 2 ≤ l) :
    0 < clockExcess ∧ ((r:ℝ)-2)*clockExcess ≤ sidorenko r (l-2) - (r:ℝ)*l ∧
      sidorenko r (l-2) - (r:ℝ)*l ≤ (r+3:ℝ)*2^(r-2) - 2*r :=
  ⟨clockExcess_pos,lower_excess hr hl,(Star.excess_at_length hr hl).2⟩

theorem strict_improvement (hr : 4 ≤ r) :
    (((r-1)/2:ℕ):ℝ)*clockExcess < ((r:ℝ)-2)*clockExcess := by
  apply mul_lt_mul_of_pos_right _ clockExcess_pos
  rw [lt_sub_iff_add_lt]
  exact_mod_cast (show (r-1)/2 + 2 < r by omega)

end FormalResearch.Discrete.Tight.Packed
