import FormalResearch.Discrete.PackedGradePlane

/-!
# Sharp number of arbitrary degree-five side checks for nine-term returns
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k s t : ℕ} (β : K ≃ₗ[Trice] Signal k)

def CheckSafe (f : K → Signal t) :=
  ∀ x : Fin 9 → K, ∑ i, Fin.append (curve β 3 (x i)) (f (x i)) = 0 →
    ¬Function.Injective x

omit [CharP K 3] [Fintype K] in
theorem check_returns (f : K → Signal t) (x : Fin 9 → K) (h : Moments x)
    (p : ∑ i, f (x i) = 0) :
    ∑ i, Fin.append (curve β 3 (x i)) (f (x i)) = 0 := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro b
    let a := grid k (2*3-1) b
    have r := h (powerIndex a.1.val) (by rw [Fintype.card_fin]; unfold powerIndex; omega)
    have y := congrFun ((map_sum β _ _).symm.trans ((congrArg β r).trans β.map_zero)) a.2
    simpa only [Finset.sum_apply,Fin.append_left,curve,Pi.zero_apply] using y
  intro b
  simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply] using congrFun p b

omit [Fintype K] in
theorem grade_lower (f : K → Signal t) (d : Fin t → ℕ)
    (p : ∀ i, Grade (d i) (fun x => f x i)) (h : CheckSafe β f) :
    k-1 ≤ ∑ i, gradeCost (d i) := by
  by_contra! e
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨v,inj,m,z⟩ := grade_bad β f d p e 0 1 one_ne_zero
    exact h _ (check_returns β f _ m z) inj

omit [Fintype K] in
theorem grade_eighth (σ : K →ₗ[Trice] Signal s) (i : Fin s) :
    Grade 4 (fun x => σ (x^8) i) := by
  have a : Grade 1 (fun x : K => x) := grade_linear (by intros; rfl)
  have b : Grade 1 (fun x : K => x^3) := grade_linear (fun x y => add_pow_char x y 3)
  have q := grade_mul (grade_mul a a) (grade_mul b b)
  rw [show (fun x => σ (x^8) i) = fun x => σ (x*x*(x^3*x^3)) i by
    funext x; rw [show x*x*(x^3*x^3)=x^8 by ring]]
  exact grade_push q (fun y => σ y i) (by intro x y; rw [map_sub]; rfl)

theorem grade_minimal (a : 2 ≤ s) (b : K ≃ₗ[Trice] Signal (2*s)) :
    (∃ f : K → Signal s, CheckSafe b f ∧ ∀ i, Grade 4 (fun x => f x i)) ∧
    ∀ t, ∀ f : K → Signal t, CheckSafe b f →
      (∀ i, Grade 5 (fun x => f x i)) → s ≤ t := by
  obtain ⟨σ,h⟩ := (plane_minimal a b).1
  have q : CheckSafe b (fun x => σ (x^8)) := by
    simpa only [CheckSafe,PlaneSafe,oddCurve,show (3:ℕ)*3-1=8 by decide] using h
  refine ⟨⟨fun x => σ (x^8),q,grade_eighth σ⟩,?_⟩
  intro t f g z
  have e := grade_lower b f (fun _ => 5) z g
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,show gradeCost 5 = 2 by decide] at e
  omega

end FormalResearch.Discrete.Tight.Packed
