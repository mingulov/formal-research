import FormalResearch.Discrete.PackedGradeWarning

/-!
# Every prescribed line lies in a bad plane below the weighted-degree threshold
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] {k t : ℕ}

omit [CharP K 3] in
theorem pad_inj (β : K ≃ₗ[Trice] Signal (k+1)) {u : K} (a : u ≠ 0) :
    ∃ L : Signal k → K, L 0 = 0 ∧ (∀ x y, L (x+y) = L x + L y) ∧
    ∀ x, x ≠ 0 → u*(L x)^3 - u^3*(L x) ≠ 0 := by
  let b := β.symm (headStep k)
  have p : β b = headStep k := β.apply_symm_apply _
  have r : b ≠ 0 := by
    intro e
    have q := congrFun p 0
    simp [e,headStep] at q
  let c := u/b
  have h : c ≠ 0 := div_ne_zero a r
  have t : u = c*b := (div_mul_cancel₀ u r).symm
  let L (x : Signal k) := c * β.symm (tailPad x)
  refine ⟨L,?_,fun x y => by simp only [L,pad_add,map_add,mul_add],?_⟩
  · have j : tailPad (0:Signal k) = 0 := by
      funext i
      refine Fin.cases ?_ ?_ i <;> simp [tailPad]
    simp [L,j]
  intro x hx
  have z : L x ≠ 0 := by
    intro e
    have y := (mul_eq_zero.mp e).resolve_left h
    have w : tailPad x = 0 := β.symm.injective (y.trans β.symm.map_zero.symm)
    apply hx
    funext i
    simpa [tailPad] using congrFun w i.succ
  have d : L x ≠ u := by
    intro e
    rw [t] at e
    have w : tailPad x = headStep k := β.symm.injective (mul_left_cancel₀ h e)
    simpa [tailPad,headStep] using congrFun w 0
  have n : L x ≠ -u := by
    intro e
    rw [t,← mul_neg] at e
    have w : tailPad x = -headStep k :=
      β.symm.injective ((mul_left_cancel₀ h e).trans (map_neg β.symm _).symm)
    simpa [tailPad,headStep] using congrFun w 0
  rw [show u*(L x)^3-u^3*(L x) = u*(L x)*(L x-u)*(L x+u) by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero a z) (sub_ne_zero.mpr d))
    (mt eq_neg_of_add_eq_zero_left n)

omit [CharP K 3] [Algebra Trice K] in
theorem moments_shift {x : Fin 9 → K} (h : Moments x) (a : K) :
    Moments (fun i => x i + a) := by
  intro j e
  have z := product_test x h (fun _ : ℕ => -a) (range j) 0 (by simpa using e)
  simpa [prod_const] using z

theorem grade_bad (β : K ≃ₗ[Trice] Signal (k+1))
    (f : K → Signal t) (d : Fin t → ℕ) (p : ∀ i, Grade (d i) (fun x => f x i))
    (e : ∑ i, gradeCost (d i) < k) (a u : K) (r : u ≠ 0) :
    ∃ v : K, let x := fun i => planeNine u v i + a
             Function.Injective x ∧ Moments x ∧ ∑ i, f (x i) = 0 := by
  obtain ⟨L,lz,la,ln⟩ := pad_inj β r
  let g (j : Fin t) (x : Signal k) := ∑ i, f (planeNine u (L x) i + a) j
  have q : ∀ j, Grade (gradeCost (d j)) (g j) :=
    fun j => grade_pull (grade_plane (grade_shift (p j) a) u) L la
  have z : ∀ j, g j 0 = 0 := by
    intro j
    unfold g
    rw [lz]
    exact grade_plane_zero (f:=fun x => f (x+a) j) u
  obtain ⟨x,hx,m⟩ := grade_warning _ _ q z e
  have b := plane_injective (plane_moments u (L x))
    (by rw [Fintype.card_fin]; exact (plane_eighth _ _).trans_ne (pow_ne_zero 2 (ln x hx)))
  refine ⟨L x,fun _ _ y => b (add_right_cancel y),moments_shift (plane_moments _ _) _,?_⟩
  funext j
  simpa only [Finset.sum_apply,Pi.zero_apply] using m j

end FormalResearch.Discrete.Tight.Packed
