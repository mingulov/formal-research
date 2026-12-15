import FormalResearch.Discrete.PackedOddKernel

/-!
# The odd-length curve and the return count

Adjoin only the projection of the final power to the old curve.
Every zero-sum list has at most one distinct value per three slots.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Module Trice K] [Fintype ι]
  {s k l : ℕ} (β : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal s)

def oddCurve (l : ℕ) (x : K) : Signal (k*(2*l-1)+s) :=
  Fin.append (curve β l x) (σ (x^(3*l-1)))

theorem odd_return (hi : Fintype.card ι = 3*l) (hl : Odd l)
    (u : IsSquare (-1:K)) (v : ∀ z : K, σ z = 0 → IsSquare z → z = 0)
    (x : ι → K) (hx : ∑ i, oddCurve β σ l (x i) = 0) : (univ.image x).card ≤ l := by
  have f : ∑ i, curve β l (x i) = 0 := by
    funext j
    have h := congrFun hx (Fin.castAdd s j)
    simpa only [Finset.sum_apply,oddCurve,Fin.append_left,Pi.zero_apply] using h
  have z : σ (∑ i, x i^(Fintype.card ι-1)) = 0 := by
    rw [hi,map_sum]
    funext j
    have h := congrFun hx (Fin.natAdd (k*(2*l-1)) j)
    simpa only [Finset.sum_apply,oddCurve,Fin.append_right,Pi.zero_apply] using h
  have m := curve_moments β hi x f
  have o : Odd (Fintype.card ι) := hi.symm ▸ (show Odd 3 by decide).mul hl
  exact few_letters x m (odd_collision x m o u (v _ z)) hi

theorem odd_count [Fintype K] [DecidableEq ι] (hi : Fintype.card ι = 3*l) (hl : Odd l)
    (u : IsSquare (-1:K)) (v : ∀ z : K, σ z = 0 → IsSquare z → z = 0) :
    #{x : ι → K | ∑ i, oddCurve β σ l (x i) = 0} ≤ Fintype.card K ^ l * l^(3*l) := by
  let decode (w : (Fin l → K) × (ι → Fin l)) : ι → K := fun i => w.1 (w.2 i)
  have bound : #{x : ι → K | ∑ i, oddCurve β σ l (x i) = 0} ≤
      (univ : Finset ((Fin l → K) × (ι → Fin l))).card := by
    apply card_le_card_of_surjOn decode
    intro x hx
    have h := odd_return β σ hi hl u v x (mem_filter.mp hx).2
    let S := univ.image x
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin l) by rw [Fintype.card_coe,Fintype.card_fin]; exact h)
    let w (i : ι) : S := ⟨x i,mem_image_of_mem x (mem_univ _)⟩
    refine ⟨(Function.extend a Subtype.val (fun _ => 0),fun i => a (w i)),mem_univ _,?_⟩
    exact funext fun i => a.injective.extend_apply Subtype.val (fun _ => 0) (w i)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hi] using bound

end FormalResearch.Discrete.Tight.Packed
