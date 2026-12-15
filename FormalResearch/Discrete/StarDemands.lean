import FormalResearch.Discrete.StarMapStep

/-!
# Independent chart costs

A single role order prescribes r different random charts. Distinct
orders for the same tuple cannot both occur.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


theorem chart_card (k : ℕ) : Fintype.card (Chart k) = (k+3).factorial := by
  rw [Fintype.card_perm,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,add_comm]

theorem loc_card (hr : r = k+3) : Fintype.card (Role k ≃ Fin r) = r.factorial := by
  let e : Role k ≃ Fin r := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega)
  rw [Fintype.card_equiv e,Fintype.card_congr e,Fintype.card_fin]

variable [Fintype J]

theorem demanded {I : Type} [DecidableEq I] [Fintype I] (w : I → Finset (Option J))
    (inj : Function.Injective w) (g : I → Chart k) :
    (uniform (Atlas k J)).mass (fun σ => ∀ i, σ (w i) = g i) =
      ((k+3).factorial:ℝ)⁻¹ ^ Fintype.card I := by
  have item := (uniform (Atlas k J)).mass_map (fun σ i => σ (w i)) (fun y => y = g)
  rw [← block_uniform,block_restrict _ w inj,block_uniform,block_uniform,Law.mass_single] at item
  have e : (fun σ : Atlas k J => ∀ i, σ (w i) = g i) =
      (fun σ : Atlas k J => (fun i => σ (w i)) = g) :=
    funext fun σ => propext funext_iff.symm
  rw [e,← item]
  simp [uniform,chart_card]

theorem mapped_rate {x : Role k → J} (h : Function.Injective x) :
    (uniform (Atlas k J)).mass (fun σ => Mapped σ x) =
      ((k+3).factorial:ℝ)⁻¹ ^ (k+3) := by
  have v := demanded (paper x) (paper_inj h) (chart x)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,add_comm 3 k] at v
  simpa only [Mapped,h,true_and] using v

end FormalResearch.Discrete.Tight.Star
