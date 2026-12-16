import FormalResearch.Discrete.PackedNormShear

/-!
# Any safe quadratic width gives the same returns at all triple lengths
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] [Fintype ι]
  {s l t : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem norm_join_zero {u : ℕ} (a : ι → Signal u) (b : ι → Signal t) :
    (∑ i, Fin.append (a i) (b i))=0 ↔ ∑ i, a i=0 ∧ ∑ i, b i=0 := by
  constructor
  · intro w
    constructor
    · funext j
      simpa only [Finset.sum_apply,Fin.append_left,Pi.zero_apply] using
        congrFun w (Fin.castAdd t j)
    funext j
    simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply] using
      congrFun w (Fin.natAdd u j)
  rintro ⟨p,q⟩
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [Finset.sum_apply,Fin.append_left,Pi.zero_apply] using congrFun p i
  intro i
  simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply] using congrFun q i

theorem norm_return (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal t) (p : ∀ i, Grade 2 (fun x => f x i)) (a : SideSafe β l f)
    (d : 3 ∣ Fintype.card ι) (x : ι → K) :
    (∑ i, Fin.append (curve β l (x i)) (f (x i))) = 0 ↔
      ∑ i, curve β l (x i) = 0 ∧ ∑ i, x i^(3^s+1) = 0 := by
  obtain ⟨L,B,r,q⟩ := norm_split β h e f p
  have j := (norm_test β h q).mp a
  rw [norm_join_zero (fun i => curve β l (x i)) (fun i => f (x i))]
  apply and_congr_right
  intro v
  rw [sum_congr (rfl : (univ : Finset ι)=univ) (fun i _ => r (x i))]
  simp only [sum_add_distrib,norm_constant d,← map_sum,v,map_zero,zero_add]
  rw [map_eq_zero_iff B j]
  exact ⟨fun w => by rw [← norm_total (orbit_field_size β) x];exact congrArg Subtype.val w,
    fun w => Subtype.ext ((norm_total _ x).trans w)⟩

theorem norm_all_lengths {u : ℕ} (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal t) (g : K → Signal u)
    (p : ∀ i, Grade 2 (fun x => f x i)) (q : ∀ i, Grade 2 (fun x => g x i))
    (a : SideSafe β l f) (b : SideSafe β l g) (d : 3 ∣ Fintype.card ι) (x : ι → K) :
    (∑ i, Fin.append (curve β l (x i)) (f (x i)))=0 ↔
      (∑ i, Fin.append (curve β l (x i)) (g (x i)))=0 :=
  (norm_return β h e f p a d x).trans (norm_return β h e g q b d x).symm

end FormalResearch.Discrete.Tight.Packed
