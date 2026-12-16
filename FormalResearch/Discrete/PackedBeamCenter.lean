import FormalResearch.Discrete.PackedBeamGate

/-!
# Centering the sextic
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K}

structure BeamCentered (x : Fin 6 → K) (B C : K) : Prop where
  moments : Moments x
  injective : Function.Injective x
  regular : B≠0
  equation : ∀ i, x i^6+B*x i+C=0

theorem beam_polynomial (p : Moments x) (f : Function.Injective x) :
    ∃ A B C : K, B≠0 ∧ ∀ i, x i^6+A*x i^3+B*x i+C=0 := by
  let a := (rootBook x).coeff
  refine ⟨a 3,a 1,a 0,?_,?_⟩
  · unfold a
    rw [rootBook_linear x p f (by decide)]
    exact six_nonzero_slope ⟨x,p,f⟩
  intro i
  have d := rootBook_eval x i
  rw [eval_eq_sum_range,rootBook_degree,sum_range_succ,rootBook_lead,Fintype.card_fin] at d
  have r : ∀ j : ℕ, j ≠ 1 → j % 3 ≠ 0 → (rootBook x).coeff j=0 :=
    fun _ b u => rootBook_sparse x p f (by decide) b u
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_one,r 5 (by decide) (by decide),r 4 (by decide) (by decide),
    r 2 (by decide) (by decide)] at d
  unfold a
  linear_combination d

theorem beam_center [Fintype K] (p : Moments x) (f : Function.Injective x) :
    ∃ v B C : K, BeamCentered (fun i => x i+v) B C := by
  obtain ⟨A,B,C,g,m⟩ := beam_polynomial p f
  have e : Function.Injective (fun z : K => z^3) := by
    intro a b t
    change a^3=b^3 at t
    apply sub_eq_zero.mp
    by_contra y
    exact pow_ne_zero 3 y (by rw [sub_pow_char (p:=3),t,sub_self])
  obtain ⟨v,r⟩ := Finite.surjective_of_injective e (-A)
  change v^3= -A at r
  refine ⟨v,B,C-v^6-B*v,six_shift p v,
    fun _ _ h => f (add_right_cancel h),g,?_⟩
  intro i
  have w : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  rw [show (x i+v)^6=((x i+v)^3)^2 by ring,add_pow_char _ _ 3,
    show v^6=(v^3)^2 by ring,r]
  linear_combination m i - (x i^3*A)*w

end FormalResearch.Discrete.Tight.Packed
