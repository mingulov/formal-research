import FormalResearch.Discrete.PackedStripScalar

/-!
# From scalar bias to a simultaneous lower bound at every compatible target
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype K] [Fintype ι] [Algebra Trice K]
  {k s l t : ℕ} (β : K ≃ₗ[Trice] Signal k)

omit [Fintype K] [CharP K 3] [Algebra Trice K] in
theorem strip_read_grade {f : K → Signal t} (p : ∀ j, Grade 2 (fun z => f z j))
    (c : Signal t) : Grade 2 (fun z => stripRead c (f z)) := by
  apply grade_finite_sum univ (fun j z => c j*f z j)
  exact fun j => grade_push (p j) (c j * ·) (fun _ _ => mul_sub _ _ _)

omit [Field K] [CharP K 3] [Algebra Trice K] in
theorem strip_mass_total (f : K → Signal t) (a : Signal t) :
    3 * (∑ c : Signal t, stripMass (fun z => stripRead c (f z)) (stripRead c a)) =
      Fintype.card K * 3^t + 2*3^t*stripMass f a := by
  have v (y : Signal t) (c : Signal t) :
      stripWeight (stripRead c y) (stripRead c a)=stripWeight (stripRead c (y-a)) 0 := by
    simp only [stripWeight,map_sub,sub_eq_zero]
  unfold stripMass
  simp only [v]
  rw [sum_comm,mul_sum]
  simp only [strip_read_count,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id,← mul_sum]
  simp only [stripWeight,sub_eq_zero]

include β in
theorem strip_lower_at (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) {f : K → Signal t} (p : ∀ j, Grade 2 (fun z => f z j))
    (a : Signal t) (e : ∀ c, (∀ z, stripRead c (stripSamples x f z)=0) → stripRead c a=0) :
    (3^s+1)*Fintype.card K ≤ 3^t*(3^s*stripMass (stripSamples x f) a+Fintype.card K) := by
  let r := (3:ℕ)^s
  let N := Fintype.card K
  let D (c : Signal t) := stripMass (fun z => stripRead c (stripSamples x f z)) (stripRead c a)
  have b (c : Signal t) :
      r*N + 2*(r+1)*N*stripWeight c 0 ≤ 3*r*D c + 2*N := by
    by_cases d : c=0
    · have q : D c=N := by
        have g (y : Signal t) : stripRead c y=0 := by rw [d,strip_read_symm,map_zero]
        simp [D,strip_mass,g,N]
      rw [q,d,stripWeight,if_pos rfl]
      exact le_of_eq (by ring)
    rw [stripWeight,if_neg d,mul_zero,add_zero]
    have b' := strip_scalar β v m h (strip_read_grade p c) (stripRead c a)
    have y : stripSamples x (fun z => stripRead c (f z)) =
        fun z => stripRead c (stripSamples x f z) := by
      funext z
      simp only [stripSamples,map_sum]
    rw [y] at b'
    exact b' (e c)
  have w := sum_le_sum (s:=univ) (fun c _ => b c)
  have j : 3*(∑ c, D c)=N*3^t+2*3^t*stripMass (stripSamples x f) a :=
    strip_mass_total _ a
  simp only [sum_add_distrib,sum_const,card_univ,strip_card,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,stripWeight,sum_ite_eq',mem_univ,if_true,mul_one] at w
  change (r+1)*N ≤ 3^t*(r*stripMass (stripSamples x f) a+N)
  have h' := congrArg (r*·) j
  nlinarith only [w,h']

end FormalResearch.Discrete.Tight.Packed
