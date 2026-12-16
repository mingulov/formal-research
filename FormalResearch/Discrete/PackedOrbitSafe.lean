import FormalResearch.Discrete.PackedOrbitList

/-!
# The full moment tests force the final kernel to miss a power orbit
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k t b l : ℕ} (β : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal t)

def OrbitSafe (l : ℕ) :=
  ∀ x : Fin (3*l) → K, ∑ i, oddCurve β σ l (x i) = 0 → ¬Function.Injective x

omit [CharP K 3] [Fintype K] in
theorem orbit_encode (e : 3*l = b+1) (x : Fin (b+1) → K) (h : Moments x)
    (p : σ (∑ i, x i^b) = 0) :
    ∑ i, oddCurve β σ l (x i) = 0 := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro w
    let z := grid k (2*l-1) w
    have r := h (powerIndex z.1.val) (by rw [Fintype.card_fin]; unfold powerIndex; omega)
    have y := congrFun ((map_sum β _ _).symm.trans ((congrArg β r).trans β.map_zero)) z.2
    simpa only [Finset.sum_apply,oddCurve,Fin.append_left,curve,Pi.zero_apply] using y
  intro w
  rw [map_sum] at p
  simpa only [Finset.sum_apply,oddCurve,Fin.append_right,Pi.zero_apply,
    show 3*l-1=b by omega] using congrFun p w

theorem orbit_exclude (e : 3*l=b+1) (p : b ∣ Fintype.card K - 1)
    (h : OrbitSafe β σ l) (z : K) (r : z ≠ 0) : σ (z^b) ≠ 0 := by
  intro a
  obtain ⟨u,m⟩ := orbit_root p
  unfold OrbitSafe at h
  rw [e] at h
  exact h _ (orbit_encode β σ e (orbitList u z b) (orbit_moments m e)
    (by rw [orbit_last m e,map_neg,a,neg_zero])) (orbit_injective m e r)

omit [CharP K 3] in
theorem orbit_fibers :
    Fintype.card K ≤ #{x | σ x = 0} * 3^t := by
  let A := univ.filter (fun x => σ x = 0)
  let B := (univ : Finset (Signal t))
  let L : Signal t → K := Function.invFun σ
  have c : (univ : Finset K).card ≤ (A ×ˢ B).card := by
    apply card_le_card_of_injOn (fun x => (x-L (σ x),σ x))
    · intro x _
      have p : σ (L (σ x)) = σ x := Function.invFun_eq ⟨x,rfl⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [map_sub,p,sub_self]⟩,mem_univ _⟩
    intro x _ y _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    rw [b] at a
    exact sub_left_injective a
  rw [card_univ,card_product,show B.card = 3^t by
    rw [show B = univ from rfl,card_univ,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card Trice=3 from ZMod.card _]] at c
  exact c

end FormalResearch.Discrete.Tight.Packed
