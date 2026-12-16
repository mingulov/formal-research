import FormalResearch.Discrete.PackedDefectSeed

/-!
# At order 81 all distinct returns are uniquely centered fifth-root sets
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev DefectParameters (K : Type) [Field K] :=
  DefectSlope K × K × Equiv.Perm (Fin 6)

variable {K : Type} [Field K] [CharP K 3] {u : Kˣ}

def defectPoint (u : Kˣ) (a : DefectSlope K) (v : K) (i : Fin 6) :=
  defectScale a * pivotSeed u i + v

theorem defect_injective (r : orderOf u=5) (a : DefectSlope K) (v : K) :
    Function.Injective (defectPoint u a v) :=
  fun _ _ e => orbit_injective (l:=2) r (by decide) (z:=1) one_ne_zero
    (mul_left_cancel₀ (defect_nonzero a) (add_right_cancel e))

def defectBuild (r : orderOf u=5) (p : DefectParameters K) : SixReturns K :=
  ⟨fun i => defectPoint u p.1 p.2.1 (p.2.2 i),by
    refine ⟨?_,(defect_injective r p.1 p.2.1).comp p.2.2.injective⟩
    intro j e
    have t : Moments (defectPoint u p.1 p.2.1) :=
      six_shift (six_scale (orbit_moments (l:=2) r (by decide) (z:=1)) _) _
    exact (Fintype.sum_equiv p.2.2 _ (fun i => defectPoint u p.1 p.2.1 i ^ j)
      (fun _ => rfl)).trans (t j e)⟩

theorem defect_read (r : orderOf u=5) (p : DefectParameters K) :
    (∑ i, (defectBuild r p).val i ^ 5)=p.1.val ∧
    (∑ i, (defectBuild r p).val i ^ 8)= -p.1.val*p.2.1^3 := by
  have v (j : ℕ) : (∑ i, (defectBuild r p).val i ^ j)=
      ∑ i, (defectScale p.1*pivotSeed u i+p.2.1)^j :=
    Fintype.sum_equiv p.2.2 _ _ (fun _ => rfl)
  rw [v,v]
  exact defect_moments r p.1 p.2.1

theorem defect_chart [Fintype K] (q : Fintype.card K=81) (r : orderOf u=5) :
    Function.Bijective (defectBuild r) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · rintro ⟨a,v,σ⟩ ⟨b,w,τ⟩ e
    have m := defect_read r (a,v,σ)
    rw [e] at m
    have h := defect_read r (b,w,τ)
    have g : a=b := Subtype.ext (m.1.symm.trans h.1)
    subst b
    have n : a.val≠0 := by intro t;have d:=a.property;simp [t] at d
    have l : v=w := frobenius_inj K 3 (mul_left_cancel₀ (neg_ne_zero.mpr n) (m.2.symm.trans h.2))
    subst w
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact Equiv.ext fun i => defect_injective r a v (congrFun (congrArg Subtype.val e) i)
  unfold DefectParameters
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    defect_slope_count q,six_count (by rw [q];decide),q]
  decide

end FormalResearch.Discrete.Tight.Packed
