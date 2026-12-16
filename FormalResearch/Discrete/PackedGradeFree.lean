import FormalResearch.Discrete.PackedGradeLine

/-!
# Exact unrestricted minimum at field order 81
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k s t : ℕ}

omit [CharP K 3] [Algebra Trice K] [Fintype K] in
theorem grade_shift_sum (f : K → Trice) (a u v : K) :
    ∑ i, f (planeNine u v i + a) = tri v (tri u f) a := by
  simp [planeNine,Fin.sum_univ_succ,tri]
  rw [show a+v+u = u+v+a by abel,show a+v-u = -(u-v)+a by abel,
    show a+v=v+a by abel,show a+u=u+a by abel,show a-u= -u+a by abel,
    show a-v+u=u-v+a by abel,show a-v-u= -(u+v)+a by abel,
    show a-v= -v+a by abel]
  abel

omit [Fintype K] in
theorem grade_unrestricted_bad (β : K ≃ₗ[Trice] Signal (k+1)) (e : 3 ≤ k)
    (f : K → Trice) (u : K) (p : u ≠ 0) :
    ∃ a v : K, let x := fun i => planeNine u v i + a
               Function.Injective x ∧ Moments x ∧ ∑ i, f (x i) = 0 := by
  obtain ⟨L,z,r,n⟩ := pad_inj β p
  let F := GaloisField 3 k
  let : Fintype F := Fintype.ofFinite _
  have m : Module.finrank Trice F = k := GaloisField.finrank 3 (by omega)
  let B := (Module.finBasisOfFinrankEq Trice F m).equivFun
  have c : 9 < Fintype.card F := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 3 k (by omega)]
    exact lt_of_lt_of_le (by decide : 9 < 3^3) (Nat.pow_le_pow_right (by decide) e)
  let g (x : F) := tri u f (L (B x))
  obtain ⟨x,y,b,h⟩ := grade_line g c
  have y0 : B y ≠ 0 := by simpa using b
  have inj := plane_injective (plane_moments u (L (B y)))
    (by rw [Fintype.card_fin]; exact (plane_eighth _ _).trans_ne (pow_ne_zero 2 (n _ y0)))
  refine ⟨L (B x),L (B y),fun _ _ w => inj (add_right_cancel w),
    moments_shift (plane_moments _ _) _,?_⟩
  have neg : L (-B y) = -L (B y) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← r,neg_add_cancel,z]
  rw [grade_shift_sum]
  simp only [tri,g,map_add,map_neg,sub_eq_add_neg,r,neg] at h ⊢
  exact h

omit [Fintype K] in
theorem grade_two (β : K ≃ₗ[Trice] Signal (k+1)) (e : 3 ≤ k)
    (f : K → Signal t) (h : CheckSafe β f) : 2 ≤ t := by
  by_contra! b
  let g (x : K) := ∑ i, f x i
  obtain ⟨a,v,j,m,z⟩ := grade_unrestricted_bad β e g 1 one_ne_zero
  refine h _ (check_returns β f _ m ?_) j
  funext i
  have one (x : K) : g x = f x i := by
    apply sum_eq_single_of_mem i (mem_univ _)
    intro l _ k
    exact (k (Fin.ext (by omega))).elim
  simpa only [Finset.sum_apply,one,Pi.zero_apply] using z

theorem grade_four_minimal (β : K ≃ₗ[Trice] Signal 4) :
    (∃ f : K → Signal 2, CheckSafe β f) ∧
    ∀ t, ∀ f : K → Signal t, CheckSafe β f → 2 ≤ t := by
  obtain ⟨g,p,_⟩ := (grade_minimal (s:=2) (by decide) β).1
  exact ⟨⟨g,p⟩,fun _ f h => grade_two (k:=3) β (by decide) f h⟩

end FormalResearch.Discrete.Tight.Packed
