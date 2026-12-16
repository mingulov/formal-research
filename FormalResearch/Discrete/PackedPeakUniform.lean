import FormalResearch.Discrete.PackedPeakReduce

/-!
# A simultaneous scalar-orbit normal form
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] {T : K →+ Trice}
  {A B : K} {f : K → Trice}

def peakForm (T : K →+ Trice) (A B z : K) := T (A*z^10+B*z^28)

omit [Fintype K] in
theorem peak_grade (T : K →+ Trice) (A B : K) : Grade 2 (peakForm T A B) := by
  have x : Grade 1 (fun y : K => y) := grade_linear (by intros;rfl)
  have s : Grade 1 (fun y : K => y^9) := grade_linear (fun y z => add_pow_char_pow y z 3 2)
  have t : Grade 1 (fun y : K => y^27) := grade_linear (fun y z => add_pow_char_pow y z 3 3)
  have a : Grade 2 (fun y : K => y^10) := by
    rw [show (fun y : K => y^10)=fun y => y^9*y by funext;ring]
    exact grade_mul s x
  have b : Grade 2 (fun y : K => y^28) := by
    rw [show (fun y : K => y^28)=fun y => y^27*y by funext;ring]
    exact grade_mul t x
  exact grade_push (grade_add (grade_push a (A*·) (fun _ _ => mul_sub _ _ _))
    (grade_push b (B*·) (fun _ _ => mul_sub _ _ _))) T (map_sub T)

omit [CharP K 3] [Fintype K] in
theorem peak_rep (T : K →+ Trice) (A : K) (d : B^27=B) :
    PeakRep T (peakForm T (-A) B) A B := by
  refine ⟨d,?_⟩
  intro x _
  simp only [peakForm,← map_sum,sum_add_distrib,← mul_sum]

theorem peak_uniform (q : Fintype.card K=729) (x : SixReturns K) :
    ∃ z : K, z≠0 ∧ ∃ e : Trice, (e=1 ∨ e= -1) ∧
      ∀ (T : K →+ Trice) (f : K → Trice) (A B : K), PeakRep T f A B →
        ∀ y, stripSamples x.val f y=e*peakForm T A B (y*z) := by
  obtain ⟨z,n,h⟩ := peak_signs q x
  refine ⟨z,n,?_⟩
  rcases h with ⟨p,w⟩|⟨p,w⟩
  · refine ⟨1,Or.inl rfl,?_⟩
    intro T f A B d y
    rw [stripSamples,d.2 _ (six_scale x.property.1 y),one_mul,peakForm]
    simp only [mul_pow,← mul_sum,p,w]
    congr 1
    ring
  refine ⟨-1,Or.inr rfl,?_⟩
  intro T f A B d y
  rw [stripSamples,d.2 _ (six_scale x.property.1 y),neg_one_mul,peakForm,← map_neg]
  simp only [mul_pow,← mul_sum,p,w]
  congr 1
  ring

theorem peak_fiber (q : Fintype.card K=729) (x : SixReturns K) (d : PeakRep T f A B) :
    stripMass (stripSamples x.val f) 0=stripMass (peakForm T A B) 0 := by
  obtain ⟨z,n,e,b,g⟩ := peak_uniform q x
  let E := Equiv.mulRight₀ z n
  have u : e≠0 := by rcases b with rfl|rfl <;> simp
  refine Fintype.sum_equiv E _ _ ?_
  intro y
  simp only [stripWeight,g T f A B d,mul_eq_zero,or_iff_right u]
  rfl

end FormalResearch.Discrete.Tight.Packed
