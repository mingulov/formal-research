import FormalResearch.Discrete.PackedTwiceRecurrence

/-!
# The doubled-power projection excludes all distinct lists
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Module Trice K] [Fintype ι]
  {s k l : ℕ} (β : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal s)

def twiceCurve (l : ℕ) (x : K) : Signal (k*(2*l-1)+s) :=
  Fin.append (curve β l x) (σ (x^(2*(3*l-1))))

theorem twice_return (hi : Fintype.card ι = 3*l) (hl : 1 ≤ l)
    (v : ∀ z : K, σ z = 0 → IsSquare z → z = 0)
    (x : ι → K) (hx : ∑ i, twiceCurve β σ l (x i) = 0) : (univ.image x).card ≤ l := by
  have f : ∑ i, curve β l (x i) = 0 := by
    funext j
    have h := congrFun hx (Fin.castAdd s j)
    simpa only [Finset.sum_apply,twiceCurve,Fin.append_left,Pi.zero_apply] using h
  have z : σ (∑ i, x i^(2*(Fintype.card ι-1))) = 0 := by
    rw [hi,map_sum]
    funext j
    have h := congrFun hx (Fin.natAdd (k*(2*l-1)) j)
    simpa only [Finset.sum_apply,twiceCurve,Fin.append_right,Pi.zero_apply] using h
  have m := curve_moments β hi x f
  refine few_letters x m ?_ hi
  intro inj
  rw [hi,tally_twice x m inj hi hl,map_neg,neg_eq_zero] at z
  have d := v _ z (IsSquare.sq _)
  have p : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i := Classical.arbitrary ι
  have w : slopeAt x i ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun e => ne_of_mem_erase hj (inj e.symm)))
  rw [odd_slope x m i,hi] at w
  exact (pow_ne_zero 2 w) d

theorem twice_count [Fintype K] [DecidableEq ι] (hi : Fintype.card ι = 3*l) (hl : 1 ≤ l)
    (v : ∀ z : K, σ z = 0 → IsSquare z → z = 0) :
    #{x : ι → K | ∑ i, twiceCurve β σ l (x i) = 0} ≤ Fintype.card K ^ l * l^(3*l) := by
  let decode (w : (Fin l → K) × (ι → Fin l)) : ι → K := fun i => w.1 (w.2 i)
  have bound : #{x : ι → K | ∑ i, twiceCurve β σ l (x i) = 0} ≤
      (univ : Finset ((Fin l → K) × (ι → Fin l))).card := by
    apply card_le_card_of_surjOn decode
    intro x hx
    have h := twice_return β σ hi hl v x (mem_filter.mp hx).2
    let S := univ.image x
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin l) by rw [Fintype.card_coe,Fintype.card_fin]; exact h)
    let w (i : ι) : S := ⟨x i,mem_image_of_mem x (mem_univ _)⟩
    refine ⟨(Function.extend a Subtype.val (fun _ => 0),fun i => a (w i)),mem_univ _,?_⟩
    exact funext fun i => a.injective.extend_apply Subtype.val (fun _ => 0) (w i)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hi] using bound

end FormalResearch.Discrete.Tight.Packed
