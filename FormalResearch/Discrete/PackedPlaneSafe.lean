import FormalResearch.Discrete.PackedPlaneList

/-!
# Which final projections exclude distinct nine-point returns?

For fields with more than nine points every nonzero square occurs
as the missing moment of an injective list. In square-cardinality
ternary fields these are precisely the obstructions.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s k : ℕ} (β : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal s)

omit [CharP K 3] [Fintype K] in
theorem plane_encode (x : Fin 9 → K) (h : Moments x) (e : σ (∑ i, x i^8) = 0) :
    ∑ i, oddCurve β σ 3 (x i) = 0 := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro b
    let a := grid k (2*3-1) b
    have r := h (powerIndex a.1.val) (by rw [Fintype.card_fin]; unfold powerIndex; omega)
    have y := congrFun ((map_sum β _ _).symm.trans ((congrArg β r).trans β.map_zero)) a.2
    simpa only [Finset.sum_apply,oddCurve,Fin.append_left,curve,Pi.zero_apply] using y
  intro b
  rw [map_sum] at e
  simpa only [Finset.sum_apply,oddCurve,Fin.append_right,Pi.zero_apply] using congrFun e b

def PlaneSafe :=
  ∀ x : Fin 9 → K, ∑ i, oddCurve β σ 3 (x i) = 0 → ¬Function.Injective x

theorem plane_bad (h : 9 < Fintype.card K) {w : K} (p : w ≠ 0) (e : σ (w^2) = 0) :
    ∃ x : Fin 9 → K, ∑ i, oddCurve β σ 3 (x i) = 0 ∧ Function.Injective x := by
  obtain ⟨u,v,b⟩ := plane_determinant h w
  have m := plane_moments u v
  have y := plane_eighth u v
  rw [b] at y
  refine ⟨planeNine u v,plane_encode β σ _ m (by rw [y,e]),plane_injective m ?_⟩
  rw [Fintype.card_fin]
  exact y.trans_ne (pow_ne_zero 2 p)

theorem plane_safe_iff (h : 9 < Fintype.card K) (u : IsSquare (-1:K)) :
    PlaneSafe β σ ↔ ∀ z : K, σ z = 0 → IsSquare z → z = 0 := by
  constructor
  · intro f z p a
    obtain ⟨w,rfl⟩ := (isSquare_iff_exists_sq _).mp a
    by_contra b
    have r : w ≠ 0 := by intro e; simp [e] at b
    obtain ⟨x,m,t⟩ := plane_bad β σ h r p
    exact f x m t
  intro a x z t
  have f := odd_return β σ (ι:=Fin 9) (l:=3) (by decide) (by decide) u a x z
  rw [card_image_of_injective _ t,card_univ,Fintype.card_fin] at f
  omega

end FormalResearch.Discrete.Tight.Packed
