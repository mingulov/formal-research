import FormalResearch.Discrete.PackedStripTail

/-!
# The extra coordinate of a quadratic scale map
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] (e : F →+* K) (U : K →+ F)
  (T : K →+ Trice) {s l : ℕ} (f : F → Signal s)

def stripWide (z : K) : Signal (s+1) := Fin.cons (T (stripTwist e U s z)) (f (U z))

theorem strip_wide_grade [CharP K 3] (p : ∀ j, Grade 2 (fun z => f z j))
    (i : Fin (s+1)) : Grade 2 (fun z => stripWide e U T f z i) := by
  refine Fin.cases ?_ ?_ i
  · simp only [stripWide,Fin.cons_zero]
    exact grade_push (strip_twist_grade e U s) T (map_sub _)
  intro j
  simp only [stripWide,Fin.cons_succ]
  exact grade_pull (p j) U (map_add _)

theorem strip_wide (p : ∀ a z, U (e a*z)=a*U z) (x : Fin (3*l) → F) (z : K) :
    stripSamples (fun i => e (x i)) (stripWide e U T f) z =
      Fin.cons (T (stripTwist e U s z * e (∑ i, x i^(3^s+1)))) (stripSamples x f (U z)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [stripSamples,Finset.sum_apply,stripWide,Fin.cons_zero,
      strip_twist_mul e U s p,← map_sum,← mul_sum]
  intro j
  simp only [stripSamples,Finset.sum_apply,stripWide,Fin.cons_succ]
  exact sum_congr rfl fun i _ => by rw [mul_comm z,p,mul_comm]

theorem strip_third (η w : K) (m : U w=0) (n : T (w*η)≠0) (b : Trice) :
    ∃ y, U y=0 ∧ T (y*η)=b := by
  rcases (show ∀ a b : Trice, a≠0 → b=0 ∨ b=a ∨ b= -a by decide) _ b n with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨w,m,rfl⟩
  exact ⟨-w,by simp [m]⟩

end FormalResearch.Discrete.Tight.Packed
