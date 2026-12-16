import FormalResearch.Discrete.ClockAssignments

/-!
# Accounting for repeated IDs

A homomorphism need not be injective. Events on the array of colour
IDs are charged by a finite union bound; the resulting term vanishes
as the alphabet grows (for fixed size and fixed number of copies).
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

theorem Law.mass_any {ι X : Type} [Fintype X] [Fintype ι] (p : Law X)
    (A : ι → X → Prop) :
    p.mass (fun x => ∃ j, A j x) ≤ ∑ j, p.mass (A j) := by
  unfold mass av
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (j : ι) x => p.p x * if A j x then 1 else 0)]
  refine sum_le_sum fun x _ => ?_
  have h : ∀ j ∈ (univ : Finset ι), 0 ≤ p.p x * if A j x then 1 else 0 :=
    fun j _ => mul_nonneg (p.nn x) (by split <;> simp)
  by_cases e : ∃ j, A j x
  · simp only [e,↓reduceIte]
    obtain ⟨j,hj⟩ := e
    simpa [hj] using single_le_sum h (mem_univ j)
  simp only [e,↓reduceIte,mul_zero]
  exact sum_nonneg h

variable {l r : ℕ} (J : Type) [Fintype J] [AddCommGroup J]

theorem same_id (j : Fin r) (a b : Fin l) :
    (uniform (Layout l r J)).mass (fun x => a ≠ b ∧ x a j = x b j) ≤
      (Fintype.card J:ℝ)⁻¹ := by
  by_cases h : a = b
  · rw [Law.mass_empty _ (fun x v => v.1 h)]
    positivity
  let f : Layout l r J → J := fun x => x a j - x b j
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro x y
    simp only [f,Pi.add_apply]
    abel
  have onto : Function.Surjective f := fun y => ⟨fun i _ => if i = a then y else 0,
    by simp [f,Ne.symm h]⟩
  have m := (uniform (Layout l r J)).mass_map f (fun y => y = 0)
  rw [uniform_add f add onto,Law.mass_single] at m
  exact le_trans (Law.mass_le _ fun x v => sub_eq_zero.mpr v.2) m.ge

theorem collision_bound (l r : ℕ) :
    (uniform (Layout l r J)).mass (fun x => ¬ NoCollision x) ≤
      (r:ℝ)*l*l/(Fintype.card J:ℝ) := by
  let p := uniform (Layout l r J)
  let A (t : Fin r × Fin l × Fin l) (x : Layout l r J) :=
    t.2.1 ≠ t.2.2 ∧ x t.2.1 t.1 = x t.2.2 t.1
  have e : ∀ x, ¬ NoCollision x → ∃ t, A t x := by
    intro x hx
    by_contra! h
    exact hx fun j a b hab => by_contra fun neq => h (j,a,b) ⟨neq,hab⟩
  refine (p.mass_le e).trans ((p.mass_any A).trans ?_)
  refine (sum_le_sum (s:=univ) (fun t _ => same_id J t.1 t.2.1 t.2.2)).trans_eq ?_
  simp [Fintype.card_prod,div_eq_mul_inv,mul_assoc]

end FormalResearch.Discrete.Tight
