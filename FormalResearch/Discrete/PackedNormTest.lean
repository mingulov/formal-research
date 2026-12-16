import FormalResearch.Discrete.PackedNormFactor

/-!
# Safety is exactly injectivity on the fixed-field norm
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {s l t : ℕ}
  (β : K ≃ₗ[Trice] Signal (2*s))

omit [Fintype K] in
theorem norm_safe_iff (f : K → Signal t) :
    SideSafe β l f ↔ ∀ x : Fin (3*l) → K,
      Moments x → Function.Injective x → ∑ a, f (x a)≠0 := by
  constructor
  · intro h x w j z
    refine h x ?_ j
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro b
      let u := grid (2*s) (2*l-1) b
      have y := w (powerIndex u.1.val) (by rw [Fintype.card_fin];unfold powerIndex;omega)
      have d := congrFun ((map_sum β _ _).symm.trans ((congrArg β y).trans β.map_zero)) u.2
      simpa only [Finset.sum_apply,Fin.append_left,curve,Pi.zero_apply] using d
    intro b
    simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply] using congrFun z b
  intro h x w j
  have p : ∑ i, curve β l (x i) = 0 := by
    funext i
    simpa only [Finset.sum_apply,Fin.append_left,Pi.zero_apply] using congrFun w (Fin.castAdd t i)
  apply h x (curve_moments β (Fintype.card_fin _) x p) j
  funext i
  simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply] using
    congrFun w (Fin.natAdd (2*s*(2*l-1)) i)

theorem norm_distinct (h : 2*(3*l-1)=3^s+1) (x : Fin (3*l) → K)
    (w : Moments x) (i : Function.Injective x) :
    ∑ j, normSymbol β (x j)≠0 := by
  have a : 1 ≤ l := by
    by_contra! q
    rw [show l=0 by omega] at h
    simp at h
  let t : Fin (3*l) := ⟨0,by omega⟩
  have p := trace_slope x t i
  rw [odd_slope x w t,Fintype.card_fin] at p
  intro v
  have u := norm_total (orbit_field_size β) x
  change (∑ j, normAtom (orbit_field_size β) (x j)) = 0 at v
  rw [v,AddSubgroup.coe_zero,← h,tally_twice x w i (Fintype.card_fin _) a] at u
  exact (pow_ne_zero 2 p) (neg_eq_zero.mp u.symm)

theorem norm_test (h : 2*(3*l-1)=3^s+1)
    {f : K → Signal t} {B : normFixed K s →+ Signal t} (p : FactorsOn β l f B) :
    SideSafe β l f ↔ Function.Injective B := by
  rw [norm_safe_iff]
  constructor
  · intro q a b e
    by_contra z
    obtain ⟨x,i,w,y⟩ := norm_realize (orbit_field_size β) h _ (sub_ne_zero.mpr z)
    apply q x w i
    refine (p x w).trans ?_
    exact (congrArg B y).trans (by rw [map_sub,e,sub_self])
  intro q x w i
  rw [p x w]
  exact (map_ne_zero_iff B q).mpr (norm_distinct β h x w i)

end FormalResearch.Discrete.Tight.Packed
