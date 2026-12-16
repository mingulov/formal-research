import FormalResearch.Discrete.PackedStripOrbit

/-!
# A finite lower bound for the actual ordered error count
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {k t l s : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_ordered (h : ∀ j<s, 3^j+3≤3*l) {f : K → Signal t}
    (p : ∀ j, Grade 2 (fun z => f z j)) :
    Fintype.card (StripReturns K l)*((3^s+1)*3^k) ≤
      3^t*(3^s*(Fintype.card (StripReturns K l)+(3^k-1)*stripMiss l f)+
        Fintype.card (StripReturns K l)*3^k) := by
  have w (x : StripReturns K l) :=
    strip_lower_at β (Fintype.card_fin _) x.property.1
      (strip_gap x.property.1 (s:=s) (by rw [Fintype.card_fin];exact h)) p 0 (fun _ _ => map_zero _)
  have e := sum_le_sum (s:=univ) (fun x _ => w x)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum,sum_add_distrib,
    ← mul_sum,strip_orbit,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,orbit_field_size β] at e
  exact e

end FormalResearch.Discrete.Tight.Packed
