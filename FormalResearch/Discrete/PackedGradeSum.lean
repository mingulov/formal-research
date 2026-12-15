import FormalResearch.Discrete.PackedGradeTri

/-!
# A finite-difference Chevalley–Warning bound for ternary checks
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k m n : ℕ} {f : Signal (k+1) → Trice}

def tailPad (x : Signal k) : Signal (k+1) := Fin.cons (0:Trice) x

def headStep (k : ℕ) : Signal (k+1) := Fin.cons (1:Trice) (0:Signal k)

theorem pad_add (x y : Signal k) : tailPad (x+y) = tailPad x + tailPad y := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [tailPad]

theorem pad_tri (x : Signal k) :
    ∑ a : Trice, f (Fin.cons a x) = tri (headStep k) f (tailPad x) := by
  have p : tailPad x + headStep k = Fin.cons (1:Trice) x := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [tailPad,headStep]
  have q : tailPad x - headStep k = Fin.cons (-1:Trice) x := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [tailPad,headStep]
  rw [show (univ : Finset Trice) = {1,0,-1} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_singleton,tri,p,q,← add_assoc]
  rfl

theorem grade_sum {g : Signal k → Trice} (e : m < 2*k) (p : Grade m g) :
    ∑ x, g x = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Trice)).sum_comp g,Fintype.sum_prod_type,
      sum_comm]
    change ∑ x : Signal k, ∑ a : Trice, g (Fin.cons a x) = 0
    simp only [pad_tri]
    by_cases a : m ≤ 1
    · rw [tri_zero _ (grade_mono p a)]
      exact sum_const_zero
    exact ih (by omega : m-2 < 2*k) (grade_pull (tri_grade _ p) _ pad_add)

variable {V : Type} [AddCommGroup V] {ι : Type}

theorem grade_check (S : Finset ι) (d : ι → ℕ) (g : ι → V → Trice)
    (p : ∀ i, Grade (d i) (g i)) :
    Grade (2*∑ i ∈ S, d i) (fun x => ∏ i ∈ S, (1-(g i x)^2)) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact grade_const _ _
  | @insert i S a ih =>
    simp only [sum_insert a,prod_insert a,mul_add]
    apply grade_mul _ ih
    rw [two_mul]
    have b := grade_mul (p i) (p i)
    simp only [sq,sub_eq_add_neg]
    exact grade_add (grade_const _ _) (grade_push b Neg.neg (by intro x y; abel))

omit [AddCommGroup V] in
theorem grade_indicator (S : Finset ι) (g : ι → V → Trice) (x : V) :
    ∏ i ∈ S, (1-(g i x)^2) = if ∀ i ∈ S, g i x = 0 then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => by rw [h i hi]; norm_num
  push Not at h
  obtain ⟨i,hi,z⟩ := h
  exact prod_eq_zero hi ((show ∀ y : Trice, y ≠ 0 → 1-y^2 = 0 by decide) _ z)

end FormalResearch.Discrete.Tight.Packed
