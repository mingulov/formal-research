import FormalResearch.Discrete.PackedPeakExpand

/-!
# Reducing each quadratic check to two coefficients
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6) {T : K →+ Trice}

omit [Algebra Trice K] [CharP K 3] in
theorem peak_norm (q : Fintype.card K=729) (z : K) : (z^28)^27=z^28 := by
  rw [pow_succ z 27,mul_pow,peak_conj q,mul_comm]

theorem peak_merge (q : Fintype.card K=729) (r : PeakReader T)
    (c : K) (x : Fin 6 → K) : T (c*(∑ i, x i^82))=T (c^9*∑ i, x i^10) := by
  have y : (∑ i, x i^82)^9=∑ i, x i^10 := by
    rw [show 9=3^2 by decide,sum_pow_char_pow]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← pow_mul,show 82*3^2=Fintype.card K+9 by rw [q];decide,pow_add,FiniteField.pow_card]
    ring
  have d : T ((c*(∑ i, x i^82))^9)=T (c*(∑ i, x i^82)) := peak_reader_frob q r _ 2
  rw [← d,mul_pow,y]

theorem peak_average (q : Fintype.card K=729) (r : PeakReader T)
    (b : K) (x : Fin 6 → K) :
    T (b*(∑ i, x i^28))=T (-(b+b^27)*(∑ i, x i^28)) := by
  have y : (∑ i, x i^28)^27=∑ i, x i^28 := by
    rw [show 27=3^3 by decide,sum_pow_char_pow]
    exact sum_congr rfl fun i _ => peak_norm q _
  have d : T ((b*(∑ i, x i^28))^27)=T (b*(∑ i, x i^28)) := peak_reader_frob q r _ 3
  rw [mul_pow,y] at d
  rw [neg_mul,add_mul,map_neg,map_add,d,plane_double,neg_neg]

def PeakRep (T : K →+ Trice) (f : K → Trice) (A B : K) : Prop :=
  B^27=B ∧ ∀ x : Fin 6 → K, Moments x →
    (∑ i, f (x i))=T (-A*(∑ i, x i^10)+B*(∑ i, x i^28))

include β in
theorem peak_reduce (r : PeakReader T) {f : K → Trice} (p : Grade 2 f) :
    ∃ A B, PeakRep T f A B := by
  have q : Fintype.card K=729 := orbit_field_size β
  obtain ⟨c,m⟩ := peak_expand β r p
  refine ⟨-(c 2+(c 4)^9),-(c 3+(c 3)^27),?_,?_⟩
  · have e (x : K) : (x+x^27)^27=x+x^27 := by
      rw [show (x+x^27)^27=x^27+(x^27)^27 from add_pow_char_pow _ _ 3 3,
        peak_conj q,add_comm]
    rw [show ∀ y : K, (-y)^27= -(y^27) by intro;ring,e]
  intro x u
  rw [m x u,peak_band q c x u,neg_neg,add_mul,map_add,map_add,map_add,map_add,
    peak_merge q r,← peak_average q r]
  abel

end FormalResearch.Discrete.Tight.Packed
