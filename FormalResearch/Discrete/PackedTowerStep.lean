import FormalResearch.Discrete.PackedTowerShield

/-!
# Descent subtracts two degrees and adds one equation
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] {l k a t : ℕ}

theorem line_kernel (β : K ≃ₗ[Trice] Signal k) (P : K →+ Signal a) (e : a<k) :
    ∃ c : K, c≠0 ∧ P c=0 := by
  by_contra! h
  have d := grade_no_kernel β P (fun _ => 1)
    (fun _ => grade_linear (by intros;rw [map_add];rfl)) (by simp)
    (fun x p v => h x p (funext v))
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at d
  omega

theorem branch_kernel (P : K →+ Signal a) (c x : K) (d : P c=0) (z : P (c*x)=0)
    (j : Fin 3) : P (c*branch x j)=0 := by
  rw [branch,mul_add,map_add,z,zero_add]
  rcases (show ∀ t : Trice, t=0 ∨ t=1 ∨ t= -1 by decide) (ternarySign j) with u|u|u <;>
    simp [u,d]

variable [CharP K 3] [Fintype K]

theorem Shield.step (β : K ≃ₗ[Trice] Signal k) (P : K →+ Signal a)
    (f : K → Signal t) (d : Fin t → ℕ) (p : ∀ i, Grade (d i) (fun x => f x i))
    (h : Shield (3*l) P f) (e : a<k) :
    ∃ (Q : K →+ Signal (a+1)) (g : K → Signal t),
      Shield l Q g ∧ ∀ i, Grade (d i-2) (fun x => g x i) := by
  obtain ⟨c,hc,v⟩ := line_kernel β P e
  obtain ⟨L,R,r⟩ := tower_section K
  let Q := restrictNext P L.toAddMonoidHom R.toAddMonoidHom c
  let g := fun x i => tri c (fun y => f y i) (c*R x)
  refine ⟨Q,g,?_,fun i => grade_pull (tri_grade c (p i)) (fun x => c*R x)
    (by intro x y;rw [map_add,mul_add])⟩
  intro ι _ w x inj m q z
  have b : ∀ i, P (c*R (x i))=0 ∧ L (x i)=0 :=
    fun i => restrict_next_zero P L.toAddMonoidHom R.toAddMonoidHom c (x i) (q i)
  have s : ∀ i, (R (x i))^3-R (x i)=x i := fun i => r _ (b i).2
  refine h (ι:=ι × Fin 3) (by rw [Fintype.card_prod,Fintype.card_fin,w];ring)
    (fun y => c*branch (R (x y.1)) y.2)
    (fun _ _ t => branch_inj x (R ∘ x) inj s (mul_left_cancel₀ hc t))
    (branch_moments x (R ∘ x) m s c) (fun y => branch_kernel P c _ v (b y.1).1 y.2) ?_
  intro j
  rw [Fintype.sum_prod_type]
  simpa only [g,branch_sum (f:=fun y => f y j)] using z j

end FormalResearch.Discrete.Tight.Packed
