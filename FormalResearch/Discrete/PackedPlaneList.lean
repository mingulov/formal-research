import FormalResearch.Discrete.PackedPlaneFrob

/-!
# Nine points and their first eight power sums

A ternary plane has zero moments up through degree seven. Its
eighth moment is the squared alternating Frobenius determinant.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3]

def planeNine (u v : K) : Fin 9 → K :=
  ![0,u,-u,v,-v,u+v,-(u+v),u-v,-(u-v)]

omit [CharP K 3] in
theorem plane_sum (u v : K) (j : ℕ) :
    ∑ i, planeNine u v i ^ j = 0^j + u^j + (-u)^j + v^j + (-v)^j +
      (u+v)^j + (-(u+v))^j + (u-v)^j + (-(u-v))^j := by
  simp [planeNine,Fin.sum_univ_succ,add_assoc]

theorem plane_moments (u v : K) : Moments (planeNine u v) := by
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  intro j h
  rw [Fintype.card_fin] at h
  rw [plane_sum]
  have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · calc
      _ = (3:K)*3 := by ring
      _ = 0 := by rw [c,mul_zero]
  · ring
  · calc
      _ = 3*(2*(u^2+v^2)) := by ring
      _ = 0 := by rw [c,zero_mul]
  · ring
  · calc
      _ = 3*(2*(u^4+4*u^2*v^2+v^4)) := by ring
      _ = 0 := by rw [c,zero_mul]
  · ring
  · calc
      _ = 3*(2*(u^6+10*u^4*v^2+10*u^2*v^4+v^6)) := by ring
      _ = 0 := by rw [c,zero_mul]
  · ring

theorem plane_eighth (u v : K) :
    ∑ i, planeNine u v i^8 = (u*v^3-u^3*v)^2 := by
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [plane_sum]
  calc
    _ = (u*v^3-u^3*v)^2 + 3*(2*u^8+37*u^6*v^2+94*u^4*v^4+37*u^2*v^6+2*v^8) := by ring
    _ = _ := by rw [show (3:K)=0 from c,zero_mul,add_zero]

omit [CharP K 3] in
theorem plane_injective {ι : Type} [Fintype ι] {x : ι → K} (h : Moments x)
    (e : ∑ i, x i^(Fintype.card ι-1) ≠ 0) :
    Function.Injective x := by
  intro i j b
  by_contra c
  have f := odd_slope x h i
  exact e (f.symm.trans (prod_eq_zero (mem_erase.mpr ⟨Ne.symm c,mem_univ _⟩) (sub_eq_zero.mpr b)))

end FormalResearch.Discrete.Tight.Packed
