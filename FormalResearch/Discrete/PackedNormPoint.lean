import FormalResearch.Discrete.PackedNormLift

/-!
# Every quadratic check is affine on the augmented curve
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s l t : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem norm_pointwise (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (q : K → Trice) (p : Grade 2 q) :
    ∃ A : normGraph K s l →+ Trice, ∀ x, q x = q 0 + A (normPoint β l x) := by
  let f := fun y => q y-q 0
  have z : f 0=0 := sub_self _
  have d : Grade 2 f := by
    unfold f
    simp only [sub_eq_add_neg]
    exact grade_add p (grade_const _ _)
  let B := fun x y => algebraMap Trice K (polar f x y)
  have a : ∀ x y t, B (x+y) t=B x t+B y t := by
    intro x y t;unfold B;rw [polar_add d z,map_add]
  have b : ∀ x y t, B x (y+t)=B x y+B x t := by
    intro x y t
    unfold B
    rw [polar_swap f x (y+t),polar_add d z,map_add,polar_swap f y x,polar_swap f t x]
  obtain ⟨c,u⟩ := norm_pair β B a b
  obtain ⟨D,v⟩ := norm_prime_section β
  choose C y using norm_lift_pair β h e
  let G : normGraph K s l →+ K :=
    ⟨⟨fun w => ∑ i, ∑ j, c i j * C i j w,by simp⟩,
      fun x y => by simp only [map_add,mul_add,sum_add_distrib]⟩
  have m : ∀ x, G (normPoint β l x)=B x x := by
    intro x
    change ∑ i, ∑ j, c i j * C i j (normPoint β l x) = _
    simp only [y,u]
  have hl : 1<3*l-1 := by
    have w := Nat.pow_le_pow_right (by decide : 0<3) e
    norm_num at w
    omega
  obtain ⟨H,r⟩ := norm_read β (m:=1) (by decide) hl (by decide)
  let U : K →+ Trice :=
    ⟨⟨fun x => f x+polar f x x,by simp only [z,polar_zero z,zero_add]⟩,norm_diagonal d z⟩
  refine ⟨U.comp H-D.comp G,?_⟩
  intro x
  rw [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    r,pow_one,m,show D (B x x)=polar f x x from v _]
  change q x = q 0 + (f x+polar f x x - _)
  rw [add_sub_cancel_right]
  unfold f
  abel

theorem norm_affine (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal t) (p : ∀ i, Grade 2 (fun x => f x i)) :
    ∃ A : normGraph K s l →+ Signal t, ∀ x, f x = f 0 + A (normPoint β l x) := by
  choose B r using fun i => norm_pointwise β h e (fun x => f x i) (p i)
  let A : normGraph K s l →+ Signal t :=
    ⟨⟨fun x i => B i x, funext (fun i => map_zero (B i))⟩,
      fun x y => funext (fun i => map_add (B i) x y)⟩
  exact ⟨A,fun x => funext (fun i => r i x)⟩

end FormalResearch.Discrete.Tight.Packed
