import FormalResearch.Discrete.PackedTraceObstruction

/-!
# Sharp degree and output thresholds
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K]
  {k s j t b l : ℕ} (β : K ≃ₗ[Trice] Signal k)

omit [CharP K 3] [Algebra Trice K] in
theorem trace_slope {ι : Type} [Fintype ι] (x : ι → K) (i : ι)
    (h : Function.Injective x) : slopeAt x i ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ hu => sub_ne_zero.mpr
    (fun e => ne_of_mem_erase hu (h e.symm)))

theorem trace_full (a : 1 ≤ l) :
    SideSafe β l (fun x => β (x^(3*l-1))) := by
  intro x w i
  have f : ∑ j, curve β l (x j) = 0 := by
    funext u
    simpa only [Finset.sum_apply,Fin.append_left,Pi.zero_apply]
      using congrFun w (Fin.castAdd k u)
  have z : ∑ j, x j^(3*l-1)=0 := by
    apply β.injective
    rw [map_sum,map_zero]
    funext u
    simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply]
      using congrFun w (Fin.natAdd (k*(2*l-1)) u)
  let j : Fin (3*l) := ⟨0,by omega⟩
  have t := odd_slope x (curve_moments β (Fintype.card_fin _) x f) j
  rw [Fintype.card_fin,z] at t
  exact trace_slope x j i t

theorem trace_eleven (i : Fin k) : Grade 3 (fun x => β (x^11) i) := by
  have a : Grade 1 (fun x : K => x) := grade_linear (by intros; rfl)
  have z : Grade 1 (fun x : K => x^9) :=
    grade_linear (fun x y => add_pow_char_pow x y 3 2)
  rw [show (fun x => β (x^11) i) = fun x => β (x*x*x^9) i by
    funext x; rw [show x*x*x^9=x^11 by ring]]
  exact grade_push (grade_mul (grade_mul a a) z) (fun y => β y i)
    (by intro x y;rw [map_sub];rfl)

variable [Fintype K]

theorem trace_four_sharp (v : 5 ∣ k) :
    (∃ f : K → Signal k, SideSafe β 4 f ∧ ∀ i, Grade 3 (fun x => f x i)) ∧
    ∀ t, ∀ f : K → Signal t, (∀ i, Grade 2 (fun x => f x i)) → ¬SideSafe β 4 f := by
  exact ⟨⟨_,trace_full β (l:=4) (by decide),trace_eleven β⟩,fun _ f => trace_four β v f⟩

theorem trace_family (β : K ≃ₗ[Trice] Signal (2*s))
    (d : 2*(3*l-1)=3^j+1) (hs : 1 ≤ s) (e : j ∣ s) :
    (∃ f : K → Signal s, SideSafe β l f ∧ ∀ i, Grade 2 (fun x => f x i)) ∧
    (∀ t, ∀ f : K → Signal t, SideSafe β l f →
      (∀ i, Grade 2 (fun x => f x i)) → s ≤ t) ∧
    (Odd l → ∀ t, ∀ f : K → Signal t, SideSafe β l f →
      (∀ i, Grade 3 (fun x => f x i)) → s ≤ t) := by
  have v : 3*l-1 ∣ 3^(2*j)-1 := by
    have c : 1 ≤ 3^j := by exact Nat.one_le_pow _ _ (by decide)
    rw [mul_comm 2 j,pow_mul,show (3^j)^2-1=(3^j+1)*(3^j-1) by
      rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul,sq];omega,← d]
    exact (dvd_mul_left _ _).mul_right _
  have hl : 1 ≤ l := by
    by_contra! q
    rw [show l=0 by omega] at d
    simp at d
  apply trace_natural β d hl hs
  obtain ⟨w,rfl⟩ := e
  rw [← mul_assoc]
  exact trace_multiple v w

end FormalResearch.Discrete.Tight.Packed
