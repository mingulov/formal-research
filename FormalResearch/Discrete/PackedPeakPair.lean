import FormalResearch.Discrete.PackedPeakLines

/-!
# No two quadratic checks can do better than 32 misses per 728 scales
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {T : K →+ Trice}

omit [CharP K 3] [Algebra Trice K] in
theorem peak_sum_weight (T : K →+ Trice) (A B C D : K) :
    peakWeight T A B+peakWeight T C D+peakWeight T (A+C) (B+D)+peakWeight T (A-C) (B-D)=
      Fintype.card K+3*peakZeros (peakForm T A B) (peakForm T C D) := by
  have e : ∀ u v : Trice, stripWeight u 0 + stripWeight v 0 + stripWeight (u+v) 0 +
      stripWeight (u-v) 0 = 1+3*(if u=0 ∧ v=0 then 1 else 0) := by
    unfold stripWeight;decide
  have a (z : K) : peakForm T (A+C) (B+D) z=peakForm T A B z+peakForm T C D z := by
    simp only [peakForm,← map_add]
    congr 1
    ring
  have b (z : K) : peakForm T (A-C) (B-D) z=peakForm T A B z-peakForm T C D z := by
    simp only [peakForm,← map_sub]
    congr 1
    ring
  simp only [peakWeight,stripMass,← sum_add_distrib,a,b,e]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,← mul_sum]
  rfl

theorem peak_pair_floor (q : Fintype.card K=729) (r : PeakReader T)
    (A C : K) {B D : K} (p : B^27=B) (v : D^27=D) :
    33≤peakZeros (peakForm T A B) (peakForm T C D) := by
  have s := peak_four q r A C p v
  rw [peak_sum_weight,q] at s
  omega

theorem peak_two_lower (β : K ≃ₗ[Trice] Signal 6)
    {f : K → Signal 2} (p : ∀ j, Grade 2 (fun z => f z j)) :
    Fintype.card (SixReturns K)*32 ≤ 728*stripMiss 2 f := by
  obtain ⟨T,r⟩ := peak_reader β
  obtain ⟨A,B,m⟩ := peak_reduce β r (p 0)
  obtain ⟨C,D,n⟩ := peak_reduce β r (p 1)
  have q : Fintype.card K=729 := orbit_field_size β
  have u := peak_cost_two q m n
  have e : peakBundle (fun z => f z 0) (fun z => f z 1)=f := by
    funext z j;fin_cases j <;> rfl
  rw [e] at u
  have w := Nat.mul_le_mul_left (Fintype.card (SixReturns K)) (peak_pair_floor q r A C m.1 n.1)
  omega

end FormalResearch.Discrete.Tight.Packed
