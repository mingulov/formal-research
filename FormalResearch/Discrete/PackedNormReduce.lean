import FormalResearch.Discrete.PackedNormRotate

/-!
# Quadratic sums factor through one norm moment
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {s l t : ℕ}
  (β : K ≃ₗ[Trice] Signal (2*s))

omit [Algebra Trice K] [Fintype K] in
theorem normEntry_add (s i j : ℕ) (x y : K) :
    normEntry s i j (x+y)=normEntry s i j x+normEntry s i j y := by
  unfold normEntry
  split_ifs
  · rw [add_pow_char_pow]
  simp

include β in
theorem norm_reduce (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (q : K → Trice) (p : Grade 2 q) :
    ∃ A : K → K, (∀ x y, A (x+y)=A x+A y) ∧
      ∀ x : Fin (3*l) → K, Moments x →
        algebraMap Trice K (∑ i, q (x i))=A (∑ i, x i^(3^s+1)) := by
  obtain ⟨c,r⟩ := norm_aggregate (l:=l) β q p
  let A := fun y : K => -∑ i, ∑ j, c i j * normEntry s i.val j.val y
  refine ⟨A,?_,?_⟩
  · intro x y
    simp only [A,normEntry_add,mul_add,sum_add_distrib,neg_add]
  intro x w
  have z : ∑ i, x i=0 := by
    have a : 0<l := by
      by_contra! m
      rw [show l=0 by omega] at h
      simp at h
    simpa only [pow_one] using w 1 (by rw [Fintype.card_fin];omega)
  rw [r x z]
  simp only [A,norm_covariance x (Fintype.card_fin _) w h e (orbit_field_size β)]

def primeRead (t : ℕ) : Signal t →+ (Fin t → K) where
  toFun := fun a i => algebraMap Trice K (a i)
  map_zero' := by funext i;exact map_zero _
  map_add' := by intro x y;funext i;exact map_add _ _ _

omit [CharP K 3] [Fintype K] in
theorem primeRead_injective (t : ℕ) : Function.Injective (primeRead (K:=K) t) := by
  intro x y h
  funext i
  exact (algebraMap Trice K).injective (congrFun h i)

include β in
theorem norm_signals (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal t) (p : ∀ i, Grade 2 (fun x => f x i)) :
    ∃ A : K →+ (Fin t → K), ∀ x : Fin (3*l) → K, Moments x →
      primeRead t (∑ i, f (x i))=A (∑ i, x i^(3^s+1)) := by
  choose B r y using fun i => norm_reduce β h e (fun x => f x i) (p i)
  let A : K →+ (Fin t → K) :=
    ⟨⟨fun z i => B i z,by funext i;simpa using r i 0 0⟩,
      fun a b => funext fun i => r i a b⟩
  refine ⟨A,?_⟩
  intro x w
  funext i
  change algebraMap Trice K ((∑ a, f (x a)) i)=B i _
  rw [Finset.sum_apply]
  exact y i x w

end FormalResearch.Discrete.Tight.Packed
