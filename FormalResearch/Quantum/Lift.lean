import FormalResearch.Quantum.Index
import FormalResearch.Quantum.Forms
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace FormalResearch.Quantum.Lift

open Matrix
open scoped ComplexOrder

def orbit (p : Pair) (f : Row → ℂ) : ℂ :=
  f (first p) + if singlePair p.1 then 0 else f (second p)

def gather (M : Sq Row) : Sq Pair :=
  Matrix.of fun p q => orbit p fun i => orbit q fun j => M i j

def sym (x : Vec A) : Vec E :=
  fun i => x (pair i).1 * x (pair i).2

theorem pair_sum (f : A → A → ℂ) :
    (∑ i, ∑ j, f i j) =
    ∑ e : E, (f (pair e).1 (pair e).2 +
      if singlePair e then 0 else f (pair e).2 (pair e).1) := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,pair,singlePair,bit0,bit1,bit2,bit3]
  abel

theorem orbit_sum (f : Row → ℂ) : (∑ i, f i) = ∑ p, orbit p f := by
  have inner (i : A) : (∑ j : A × B, f (i,j)) =
      ∑ j : A, ∑ b : B, f (i,j,b) := Fintype.sum_prod_type _
  rw [Fintype.sum_prod_type f,Fintype.sum_prod_type (fun p : Pair => orbit p f)]
  simp only [inner]
  rw [pair_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : singlePair e <;> simp only [orbit,first,second,h,if_true,if_false,
    add_zero,Finset.sum_add_distrib]

theorem orbit_over_sum (p : Pair) (f : Row → Pair → ℂ) :
    orbit p (fun r => ∑ s, f r s) = ∑ s, orbit p (fun r => f r s) := by
  by_cases e : singlePair p.1 <;> simp only [orbit,e,if_true,if_false,add_zero,
    Finset.sum_add_distrib]

/-- Pull back a form to the ten unnormalized symmetric coordinates.
This explicitly includes both orientations except at a diagonal pair. -/
theorem gather_quad (M : Sq Row) (x : Vec A) (y : Vec B) :
    quad (gather M) (simple (sym x) y) = quad M (simple x (simple x y)) := by
  let z := simple x (simple x y)
  let u := simple (sym x) y
  have one (p : Pair) : z (first p) = u p := by
    simp only [z,u,first,simple,sym,mul_assoc]
  have two (p : Pair) : z (second p) = u p := by
    simp only [z,u,second,simple,sym]
    ring
  change quad (gather M) u = quad M z
  rw [quad_sum,quad_sum,orbit_sum (fun i => ∑ j, star (z i) * M i j * z j)]
  apply Finset.sum_congr rfl
  intro p _
  have inner (i : Row) : (∑ j, star (z i) * M i j * z j) =
      ∑ q, orbit q (fun j => star (z i) * M i j * z j) := orbit_sum _
  simp only [inner,orbit_over_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hp : singlePair p.1 <;> by_cases hq : singlePair q.1 <;>
    simp only [gather,Matrix.of_apply,orbit,hp,hq,if_true,if_false,one,two] <;> ring

def repeatBlock (W : Sq (A × B)) : Sq Row :=
  Matrix.of fun i j => if i.1 = j.1 then W i.2 j.2 else 0

theorem repeat_quad (W : Sq (A × B)) (x : Vec A) (u : Vec (A × B)) :
    quad (repeatBlock W) (simple x u) = (star x ⬝ᵥ x) * quad W u := by
  rw [quad_sum,quad_sum,Fintype.sum_prod_type]
  unfold dotProduct
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [simple,repeatBlock,Matrix.of_apply,if_true,Pi.star_apply,star_mul]
    ring
  · intro j _ ne
    simp only [repeatBlock,Matrix.of_apply,if_neg ne.symm,mul_zero,zero_mul,Finset.sum_const_zero]
  · simp

theorem lift_identity (W : Sq (A × B)) (P R : Sq Pair) (S : Sq Row)
    (formula : gather (repeatBlock W - ptIn S) = P + ptOut R) (x : Vec A) (y : Vec B) :
    (star x ⬝ᵥ x) * quad W (simple x y) =
      quad P (simple (sym x) y) + quad R (simple (sym x) (star y)) +
        quad S (simple (star x) (simple x y)) := by
  have h := gather_quad (repeatBlock W - ptIn S) x y
  have sub (U V : Sq Row) (v : Vec Row) :
      quad (U-V) v = quad U v - quad V v := by
    rw [quad,sub_mulVec,dotProduct_sub]
    rfl
  rw [formula,quad_add,partial_out_quad,sub,repeat_quad,partial_in_quad] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem block_of_lift {W : Sq (A × B)} {P R : Sq Pair} {S : Sq Row}
    (formula : gather (repeatBlock W - ptIn S) = P + ptOut R)
    (hP : P.PosSemidef) (hR : R.PosSemidef) (hS : S.PosSemidef) :
    BlockPositive W := by
  intro x y
  by_cases z : x = 0
  · rw [z]
    simp [quad_sum,simple]
  have pos : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr z
  have bound : 0 ≤ (star x ⬝ᵥ x) * quad W (simple x y) := by
    rw [lift_identity W P R S formula]
    exact add_nonneg (add_nonneg (quad_nonneg hP _) (quad_nonneg hR _)) (quad_nonneg hS _)
  exact le_of_mul_le_mul_left (by rwa [mul_zero]) pos

end FormalResearch.Quantum.Lift
