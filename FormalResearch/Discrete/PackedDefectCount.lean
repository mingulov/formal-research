import FormalResearch.Discrete.PackedDefectChart

/-!
# An exact decomposition of the scalar defect count
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {u : Kˣ}

def defectOrbit (u : Kˣ) (f : K → Trice) (a : DefectSlope K) (v : K) :=
  ∑ i, f (defectPoint u a v i)

variable [Fintype K]

def defectTotal (f : K → Trice) : ℕ :=
  ∑ x : SixReturns K, if ∑ i, f (x.val i)=0 then 1 else 0

def defectSlice (u : Kˣ) (f : K → Trice) (a : DefectSlope K) : ℕ :=
  ∑ v : K, if defectOrbit u f a v=0 then 1 else 0

omit [CharP K 3] in
theorem defect_total (f : K → Trice) :
    defectTotal f = #{x : Fin 6 → K | Moments x ∧ Function.Injective x ∧ ∑ i, f (x i)=0} := by
  let g (x : SixReturns K) := ∑ i, f (x.val i)=0
  have d : defectTotal f=Fintype.card {x : SixReturns K // g x} := by
    rw [Fintype.card_subtype]
    simp [defectTotal,g,sum_boole]
  rw [d,← Fintype.card_subtype]
  let E : {x : SixReturns K // g x} ≃ PivotBad f :=
    ⟨fun x => ⟨_, x.val.property.1,x.val.property.2,x.property⟩,
      fun x => ⟨⟨_,x.property.1,x.property.2.1⟩,x.property.2.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Fintype.card_congr E

theorem defect_count (q : Fintype.card K=81) (r : orderOf u=5) (f : K → Trice) :
    defectTotal f=720 * ∑ a : DefectSlope K, defectSlice u f a := by
  let E := Equiv.ofBijective (defectBuild r) (defect_chart q r)
  have t (a : DefectSlope K) (v : K) (σ : Equiv.Perm (Fin 6)) :
      ∑ i, f ((E (a,v,σ)).val i)=defectOrbit u f a v :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  unfold defectTotal
  rw [← E.sum_comp]
  simp only [DefectParameters,Fintype.sum_prod_type,defectSlice,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro v _
  refine Eq.trans (sum_congr rfl (g:=fun _ => if defectOrbit u f a v=0 then (1:ℕ) else 0)
    (fun σ _ => by rw [t])) ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem defect_exact (q : Fintype.card K=81) (r : orderOf u=5) (f : K → Trice)
    (a : DefectSlope K) (h : ∀ x : SixReturns K, ∑ i, f (x.val i)=0 ↔ ∑ i, x.val i ^ 5=a.val) :
    defectTotal f=720*81 := by
  have d (b : DefectSlope K) (v : K) : defectOrbit u f b v=0 ↔ b=a := by
    have g := h (defectBuild r (b,v,Equiv.refl (Fin 6)))
    rw [(defect_read r _).1] at g
    exact g.trans Subtype.val_inj
  rw [defect_count q r]
  simp [defectSlice,d,q]

end FormalResearch.Discrete.Tight.Packed
