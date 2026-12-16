import FormalResearch.Discrete.PackedStripDual

/-!
# Encoding the polar form by one linearized polynomial
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {k : ℕ}
  (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_pair {f : K → Trice} (p : Grade 2 f) (z : f 0=0) :
    ∃ T : K →+ Trice, (∃ x, T x≠0) ∧ ∃ c : Fin k → K, ∀ x y,
      polar f x y = T (polyAdd c x*y) := by
  obtain ⟨T,u⟩ := strip_reader β
  let F (x : K) : K →+ Trice :=
    ⟨⟨fun y => polar f x y,by rw [polar_swap,polar_zero z]⟩,by
      intro a b
      change polar f x (a+b)=polar f x a+polar f x b
      rw [polar_swap,polar_add p z,polar_swap f a,polar_swap f b]⟩
  choose U h using fun x => strip_dual β T u (F x)
  have d (x y : K) : U (x+y)=U x+U y := by
    apply strip_separate u
    intro v
    rw [add_mul,map_add,h,h,h]
    exact polar_add p z x y v
  obtain ⟨c,m⟩ := norm_expand β U d
  exact ⟨T,u,c,fun x y => by rw [m,h];rfl⟩

variable {ι : Type} [Fintype ι]

def stripCoeff (x : ι → K) (c : Fin k → K) (j : Fin k) :=
  c j * ∑ i, x i^(3^j.val+1)

omit [CharP K 3] [Algebra Trice K] [Fintype K] in
theorem strip_expand (x : ι → K) (c : Fin k → K) (v : K) :
    ∑ i, polyAdd c (v*x i)*x i=polyAdd (stripCoeff x c) v := by
  simp only [polyAdd,stripCoeff,Finset.sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [mul_pow,pow_succ (x i)]
  ring

end FormalResearch.Discrete.Tight.Packed
