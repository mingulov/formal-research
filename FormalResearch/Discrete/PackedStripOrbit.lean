import FormalResearch.Discrete.PackedStripImage

/-!
# Double counting nonzero scales over all ordered distinct returns
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev StripReturns (K : Type) [Field K] (l : ℕ) :=
  {x : Fin (3*l) → K // Moments x ∧ Function.Injective x}

variable {K : Type} [Field K] {t l : ℕ}

def stripScale {z : K} (a : z≠0) (x : StripReturns K l) : StripReturns K l :=
  ⟨fun i => z*x.val i,six_scale x.property.1 z,fun _ _ j => x.property.2 (mul_left_cancel₀ a j)⟩

def stripEquiv {z : K} (a : z≠0) : StripReturns K l ≃ StripReturns K l :=
  ⟨stripScale a,stripScale (inv_ne_zero a),fun _ => Subtype.ext (funext
    (fun _ => inv_mul_cancel_left₀ a _)),fun _ => Subtype.ext (funext
    (fun _ => mul_inv_cancel_left₀ a _))⟩

variable [Fintype K]

def stripMiss (l : ℕ) (f : K → Signal t) : ℕ :=
  stripMass (fun x : StripReturns K l => ∑ i, f (x.val i)) 0

theorem strip_miss (l : ℕ) (f : K → Signal t) :
    stripMiss l f = #{x : Fin (3*l) → K | Moments x ∧ Function.Injective x ∧ ∑ i, f (x i)=0} := by
  unfold stripMiss
  rw [strip_mass,← Fintype.card_subtype,← Fintype.card_subtype]
  let E : {x : StripReturns K l // ∑ i, f (x.val i)=0} ≃
      {x : Fin (3*l) → K // Moments x ∧ Function.Injective x ∧ ∑ i, f (x i)=0} :=
    ⟨fun x => ⟨_,x.val.property.1,x.val.property.2,x.property⟩,
      fun x => ⟨⟨_,x.property.1,x.property.2.1⟩,x.property.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.card_congr E

theorem strip_orbit (l : ℕ) (f : K → Signal t) :
    (∑ x : StripReturns K l, stripMass (stripSamples x.val f) 0) =
      Fintype.card (StripReturns K l) + (Fintype.card K-1)*stripMiss l f := by
  let S := StripReturns K l
  have e (z : K) : (∑ x : S, stripWeight (stripSamples x.val f z) 0)=
      (if z=0 then Fintype.card S else 0)+(if z≠0 then stripMiss l f else 0) := by
    by_cases a : z=0
    · have t (x : S) : stripSamples x.val f 0=0 := by
        funext j
        simp [stripSamples,Finset.sum_apply,nsmul_eq_mul,show (3:Trice)=0 by decide]
      simp [a,t,stripWeight]
    rw [if_neg a,if_pos a,zero_add]
    exact Fintype.sum_equiv (stripEquiv a) _ (fun x : S => stripWeight (∑ i, f (x.val i)) 0)
      (fun _ => rfl)
  unfold stripMass
  rw [sum_comm,sum_congr rfl (fun z _ => e z),sum_add_distrib,
    sum_ite_eq',if_pos (mem_univ _),← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,
    ← Fintype.card_subtype,Fintype.card_subtype_compl (fun z : K => z=0),Fintype.card_subtype_eq]

end FormalResearch.Discrete.Tight.Packed
