import FormalResearch.Discrete.PackedOddSlope

/-!
# A projection whose kernel avoids every nonzero square

Take a nonsquare multiple of the subfield of index two (in
extension degree), and quotient by it over the prime field.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra Trice F] [Algebra Trice K] [CharP K 3]

theorem odd_subfield_square (f : F →ₐ[Trice] K) (n : Odd (Fintype.card F))
    (c : Fintype.card K = Fintype.card F ^ 2) (x : F) :
    IsSquare (f x) := by
  by_cases z : x = 0
  · exact ⟨0,by simp [z]⟩
  have p : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have a := (FiniteField.isSquare_iff p ((map_ne_zero_iff f f.injective).mpr z)).mpr
  have m : Fintype.card K/2 = (Fintype.card F-1)*(Fintype.card F/2+1) := by
    obtain ⟨w,y⟩ := n
    rw [c,y,show (2*w+1)/2 = w by omega,show 2*w+1-1 = 2*w by omega,
      show (2*w+1)^2 = 2*(2*w*(w+1))+1 by ring]
    omega
  apply a
  rw [m,pow_mul,← map_pow,FiniteField.pow_card_sub_one_eq_one x z,map_one,one_pow]

theorem odd_projection {s : ℕ} (f : F →ₐ[Trice] K) (n : Odd (Fintype.card F))
    (c : Fintype.card K = Fintype.card F ^ 2)
    (a : Module.finrank Trice F = s) (b : Module.finrank Trice K = 2*s) :
    IsSquare (-1:K) ∧ ∃ σ : K →ₗ[Trice] Signal s,
      ∀ x : K, σ x = 0 → IsSquare x → x = 0 := by
  have u := odd_subfield_square f n c
  refine ⟨by simpa using u (-1),?_⟩
  obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare (F:=K)
    (by rw [ringChar.eq K 3]; decide)
  have h : v ≠ 0 := by intro z; exact hv ⟨0,by simp [z]⟩
  let g : F →ₗ[Trice] K := (LinearMap.mulLeft Trice v).comp f.toLinearMap
  have inj : Function.Injective g := fun _ _ e => f.injective (mul_left_cancel₀ h e)
  let W := LinearMap.range g
  have m : Module.finrank Trice (K ⧸ W) = s := by
    have r : Module.finrank Trice W = s := (LinearMap.finrank_range_of_inj inj).trans a
    have t := W.finrank_quotient_add_finrank
    omega
  let β := (Module.finBasisOfFinrankEq Trice (K ⧸ W) m).equivFun
  refine ⟨β.toLinearMap.comp W.mkQ,?_⟩
  intro x z q
  have j : W.mkQ x = 0 := β.injective ((show β (W.mkQ x) = 0 from z).trans β.map_zero.symm)
  obtain ⟨y,rfl⟩ := (Submodule.Quotient.mk_eq_zero W).mp j
  by_cases t : y = 0
  · exact t.symm ▸ g.map_zero
  have l := q.div (u y)
  change IsSquare ((v*f y)/f y) at l
  rw [mul_div_cancel_right₀ _ ((map_ne_zero_iff f f.injective).mpr t)] at l
  exact (hv l).elim

end FormalResearch.Discrete.Tight.Packed
