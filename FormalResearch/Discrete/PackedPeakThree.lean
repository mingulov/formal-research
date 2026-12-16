import FormalResearch.Discrete.PackedPeakWitness

/-!
# The norm packet is exact already at width three
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6) {n : ℕ}

theorem peak_three :
    ∃ σ : K →ₗ[Trice] Signal 3, SideSafe β 2 (fun z => σ (z^28)) := by
  obtain ⟨σ,e⟩ := twice_common (s:=3) β (by decide)
  let B := σ.toAddMonoidHom.comp (normFixed K 3).subtype
  have u : FactorsOn (s:=3) β 5 (fun z => σ (z^28)) B := by
    intro x _
    rw [map_sum]
    rfl
  have w : Function.Injective B := (norm_test (s:=3) β (by decide) u).mp
    (e 5 (by decide))
  refine ⟨σ,(norm_safe_iff (s:=3) β _).mpr ?_⟩
  intro x m i y
  have z : B (∑ j, normSymbol (s:=3) β (x j))=B 0 := by
    rw [map_sum,map_zero]
    exact y
  have a : (∑ j, x j^28)=0 := by
    have d := norm_total (s:=3) (orbit_field_size β) x
    exact d.symm.trans (congrArg Subtype.val (w z))
  obtain ⟨t,r,p⟩ := peak_signs (orbit_field_size β) (⟨x,m,i⟩ : SixReturns K)
  rcases p with p|p
  · exact pow_ne_zero 28 r (p.2.symm.trans a)
  exact neg_ne_zero.mpr (pow_ne_zero 28 r) (p.2.symm.trans a)

include β in
theorem peak_large (d : 3≤n) :
    ∃ f : K → Signal n, (∀ j, Grade 2 (fun z => f z j)) ∧ stripMiss 2 f=0 := by
  obtain ⟨σ,e⟩ := peak_three β
  let f (z : K) (i : Fin n) := if a : i.val<3 then σ (z^28) ⟨i.val,a⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro i
    by_cases a : i.val<3
    · simp only [f,dif_pos a];exact trace_power σ 3 _
    simp only [f,dif_neg a]
    exact grade_const _ _
  rw [strip_miss,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨u,v,p⟩ := (mem_filter.mp hx).2
  apply (norm_safe_iff (s:=3) β _).mp e x u v
  funext i
  simpa only [Finset.sum_apply,f,Fin.val_castLE,dif_pos i.isLt,Fin.eta,Pi.zero_apply] using
    congrFun p (Fin.castLE d i)

end FormalResearch.Discrete.Tight.Packed
