import FormalResearch.Discrete.PackedDefectMove

/-!
# A fivefold character cover at each prescribed center
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {u : Kˣ}

def defectPower (u : Kˣ) (p : DefectSlope K × Fin 5) : {z : K // z≠0} :=
  ⟨(u:K)^p.2.val*defectScale p.1,mul_ne_zero (pow_ne_zero _ u.ne_zero) (defect_nonzero _)⟩

theorem defect_power (q : Fintype.card K=81) (r : orderOf u=5) :
    Function.Bijective (defectPower u) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · have e (p) : -(defectPower u p).val^5=p.1.val := by
      simp only [defectPower,mul_pow,pow_right_comm (u:K) p.2.val 5,orbit_unity r,one_pow,
        one_mul,defect_scale]
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have d := e (a,i)
    rw [h,e] at d
    have g : b=a := Subtype.ext d
    subst b
    have s := mul_right_cancel₀ (defect_nonzero a) (congrArg Subtype.val h)
    exact Prod.ext rfl (Fin.ext (orbit_power_inj u (mem_range.mpr (by rw [r];exact i.isLt))
      (mem_range.mpr (by rw [r];exact j.isLt)) s))
  rw [Fintype.card_prod,defect_slope_count q,Fintype.card_fin,
    Fintype.card_subtype_compl (fun z : K => z=0),Fintype.card_subtype_eq,q]

omit [Fintype K] in
theorem defect_link (f : K → Trice) (a : DefectSlope K) (v : K) :
    packet u 5 (fun x => f (x+v)) (defectScale a)=defectOrbit u f a v := by
  apply sum_congr rfl
  intro i _
  have d : orbitList u (defectScale a) 5 i=defectScale a*pivotSeed u i := by
    refine Fin.cases ?_ ?_ i <;> simp [pivotSeed,orbitList]
  rw [d]
  rfl

theorem defect_packet_count (q : Fintype.card K=81) (r : orderOf u=5)
    (f : K → Trice) (v : K) :
    (∑ z : K, packet u 5 (fun x => f (x+v)) z ^ 2) =
      5 * ∑ a, defectOrbit u f a v ^ 2 := by
  let g := packet u 5 (fun x => f (x+v))
  have t (a : DefectSlope K) (j : Fin 5) :
      g (defectPower u (a,j)).val=defectOrbit u f a v :=
    (packet_powers r _ (defectScale a) j.val).trans (defect_link f a v)
  have h : ∑ z : {x : K // ¬x≠0}, g z.val^2=0 := by
    apply sum_eq_zero
    intro z _
    rw [not_ne_iff.mp z.property]
    unfold g
    rw [packet_zero (l:=2) (by decide),zero_pow (by decide : 2≠0)]
  have d := Fintype.sum_subtype_add_sum_subtype (fun x : K => x≠0) (fun z => g z^2)
  rw [h,add_zero] at d
  let E := Equiv.ofBijective (defectPower u) (defect_power q r)
  refine d.symm.trans ?_
  rw [← E.sum_comp,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro a _
  change ∑ j, g (defectPower u (a,j)).val^2=_
  simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end FormalResearch.Discrete.Tight.Packed
