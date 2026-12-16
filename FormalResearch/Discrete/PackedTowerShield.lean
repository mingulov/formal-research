import FormalResearch.Discrete.PackedTowerSection

/-!
# Pointwise restrictions on base lists
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] {l k a t : ℕ}

/-- Safety with linear restrictions on each input point rather than on
the aggregate. Unlike the side checks, a restriction must vanish separately. -/
def Shield (l : ℕ) (P : K →+ Signal a) (f : K → Signal t) :=
  ∀ {ι : Type} [Fintype ι], Fintype.card ι=3*l → ∀ x : ι → K,
    Function.Injective x → Moments x → (∀ i, P (x i)=0) →
      (∀ j, ∑ i, f (x i) j=0) → False

theorem side_shield (β : K ≃ₗ[Trice] Signal k) (f : K → Signal t)
    (h : SideSafe β l f) : Shield l (0 : K →+ Signal 0) f := by
  intro ι _ v x inj m _ q
  let e := (Fintype.equivFinOfCardEq v).symm
  refine h (x ∘ e) ?_ (inj.comp e.injective)
  rw [Fintype.sum_equiv e (fun i => Fin.append (curve β l ((x ∘ e) i)) (f ((x ∘ e) i)))
    (fun i => Fin.append (curve β l (x i)) (f (x i))) (fun _ => rfl)]
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro w
    let y := grid k (2*l-1) w
    have g := m (powerIndex y.1.val) (by unfold powerIndex;omega)
    have c := congrFun ((map_sum β _ _).symm.trans ((congrArg β g).trans β.map_zero)) y.2
    simpa only [Finset.sum_apply,Fin.append_left,curve,Pi.zero_apply] using c
  intro w
  simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply] using q w

omit [Algebra Trice K] in
def restrictNext (P : K →+ Signal a) (L : K →+ Signal 1) (R : K →+ K) (c : K) :
    K →+ Signal (a+1) where
  toFun := fun x => Fin.append (P (c*R x)) (L x)
  map_zero' := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_add' := by
    intro x y
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [mul_add]

omit [Algebra Trice K] in
theorem restrict_next_zero (P : K →+ Signal a) (L : K →+ Signal 1)
    (R : K →+ K) (c x : K) (v : restrictNext P L R c x=0) :
    P (c*R x)=0 ∧ L x=0 := by
  constructor
  · funext i
    simpa [restrictNext] using congrFun v (Fin.castAdd 1 i)
  funext i
  simpa [restrictNext] using congrFun v (Fin.natAdd a i)

end FormalResearch.Discrete.Tight.Packed
