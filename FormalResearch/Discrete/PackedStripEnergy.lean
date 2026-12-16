import FormalResearch.Discrete.PackedStripCollision

/-!
# A simultaneous second-moment bound at arbitrary width
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype K] [Fintype ι] [Algebra Trice K]
  {k s l t : ℕ} (β : K ≃ₗ[Trice] Signal k)

def StripIndependent {V : Type} (g : V → Signal t) : Prop :=
  ∀ c, (∀ z, stripRead c (g z)=0) → c=0

include β in
theorem strip_energy (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) {f : K → Signal t} (p : ∀ j, Grade 2 (fun z => f z j))
    (w : StripIndependent (stripSamples x f)) :
    3^t*(3^s)^2*(∑ b, stripMass (stripSamples x f) b^2) + (Fintype.card K)^2 ≤
      ((3^s)^2+3^t)*(Fintype.card K)^2 := by
  let N := Fintype.card K
  let R := (3:ℕ)^s
  let G := stripSamples x f
  let D (c : Signal t) := stripPairs (fun z => stripRead c (G z))
  have d (c : Signal t) :
      R^2*(3*D c)+2*N^2*stripWeight c 0 ≤
        (R^2+2)*N^2+2*R^2*N^2*stripWeight c 0 := by
    by_cases a : c=0
    · have g (y : Signal t) : stripRead c y=0 := by rw [a,strip_read_symm,map_zero]
      have b : D c=N^2 := by simp [D,stripPairs,g,N,stripWeight,sq]
      rw [b,stripWeight,if_pos a];exact le_of_eq (by ring)
    rw [stripWeight,if_neg a,mul_zero,mul_zero,add_zero,add_zero]
    let u z := stripRead c (f z)
    have b : stripSamples x u=(fun z => stripRead c (G z)) := by
      funext z
      simp only [G,stripSamples,u,map_sum]
    have y := strip_read_grade p c
    have e := (strip_radical β v m h y).resolve_left
      (fun q => a (w c (fun z => (congrFun b z).symm.trans (q z))))
    have r := strip_pair_bound (stripSamples x u) (six_charge v x m y)
      (by simp [stripSamples,v,nsmul_eq_mul,show (3:Trice)=0 by decide])
    unfold D
    rw [← b]
    refine (Nat.mul_le_mul_left _ r).trans ?_
    change R^2*(N^2+2*N*_)≤(R^2+2)*N^2
    have z : R^2*(stripRadical (stripSamples x u)).card≤N := e
    linarith only [Nat.mul_le_mul_left (2*N) z]
  have a := sum_le_sum (s:=univ) (fun c _ => d c)
  simp only [sum_add_distrib,sum_const,card_univ,strip_card,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,stripWeight,sum_ite_eq',mem_univ,if_true,mul_one] at a
  have b : 3*(∑ c, D c)=3^t*N^2+2*3^t*(∑ y, stripMass G y^2) := strip_transform G
  rw [b] at a
  change 3^t*R^2*(∑ y, stripMass G y^2)+N^2≤(R^2+3^t)*N^2
  linarith only [a]

end FormalResearch.Discrete.Tight.Packed
