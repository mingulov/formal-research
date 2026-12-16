import FormalResearch.Discrete.PackedSixRank

/-!
# A scaled-list budget requiring only one witness
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] {k s t l d : ℕ}

theorem six_affine (v : Fintype.card ι=3*l) (x : ι → K) (m : Moments x)
    {g : K → Trice} (p : Grade 1 g) : ∑ i, g (x i)=0 := by
  by_cases a : l=0
  · have z : (univ : Finset ι)=∅ := card_eq_zero.mp (by rw [card_univ,v,a,mul_zero])
    rw [z,sum_empty]
  have b : ∑ i, x i=0 := by simpa only [pow_one] using m 1 (by omega)
  let A : K →+ Trice := ⟨⟨fun y => g y - g 0,sub_self _⟩,by
    intro y u
    have c : g (y+u)-g y=g (0+u)-g 0 := p u y 0
    rw [zero_add] at c
    change g (y+u)-g 0=g y-g 0+(g u-g 0)
    rw [← c]
    abel⟩
  have e : ∑ i, A (x i)=0 := by rw [← map_sum,b,map_zero]
  change ∑ i, (g (x i)-g 0)=0 at e
  simpa only [sum_sub_distrib,sum_const,card_univ,v,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,show (3:Trice)=0 by decide,zero_mul,sub_zero] using e

def sixCost (d : ℕ) := if d≤1 then 0 else d

theorem six_charge (v : Fintype.card ι=3*l) (x : ι → K) (m : Moments x)
    {g : K → Trice} (p : Grade d g) :
    Grade (sixCost d) (fun z => ∑ i, g (z*x i)) := by
  unfold sixCost
  split
  · next h =>
    exact fun z y => (six_affine v _ (six_scale m z) (grade_mono p h)).trans
      (six_affine v _ (six_scale m y) (grade_mono p h)).symm
  exact grade_finite_sum _ (fun i z => g (z*x i))
    (fun i => grade_pull p (fun z => z*x i) (fun _ _ => add_mul _ _ _))

variable [Algebra Trice K] (β : K ≃ₗ[Trice] Signal k)

/-- A single witness of any length suffices; no root-of-unity orbit is assumed. -/
theorem six_budget (v : Fintype.card ι=3*l) (x : ι → K) (m : Moments x)
    (r : Function.Injective x) (f : K → Signal t) (h : SideSafe β l f)
    (d : Fin t → ℕ) (p : ∀ j, Grade (d j) (fun y => f y j)) :
    k ≤ ∑ j, sixCost (d j) := by
  refine grade_no_kernel β (fun z j => ∑ i, f (z*x i) j) _ (fun j => six_charge v x m (p j)) ?_ ?_
  · intro j
    simp only [zero_mul,sum_const,card_univ,v,nsmul_eq_mul,Nat.cast_mul,
      Nat.cast_ofNat,show (3:Trice)=0 by decide,zero_mul]
  intro z u q
  exact side_shield β f h v _ (fun _ _ e => r (mul_left_cancel₀ u e)) (six_scale m z)
    (fun _ => rfl) q

end FormalResearch.Discrete.Tight.Packed
