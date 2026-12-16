import FormalResearch.Discrete.PackedPivotPower

/-!
# Character extraction for the polynomial and its square
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {m y : ℕ}

def pivotPoly (c : ℕ → K) (x : K) := ∑ i ∈ Icc 1 80, c i*x^i

theorem pivot_read (q : Fintype.card K=81) (c : ℕ → K) (a : m∈Icc 1 80) :
    ∑ x : K, x^(240-m)*pivotPoly c x = -c m := by
  have p := mem_Icc.mp a
  simp only [pivotPoly,mul_sum]
  rw [sum_comm]
  have d (i : ℕ) (u : i∈Icc 1 80) :
      ∑ x : K, x^(240-m)*(c i*x^i) = if i=m then -c i else 0 := by
    have e := mem_Icc.mp u
    simp only [mul_left_comm _ (c i),← pow_add,← mul_sum]
    rw [pivot_power_sum q (by omega)]
    simp only [show 80∣240-m+i ↔ i=m by omega]
    split <;> simp
  rw [sum_congr rfl d,sum_ite_eq',if_pos a]

theorem pivot_pair_read (q : Fintype.card K=81) (c : ℕ → K) (a : y≤160)
    (i : ℕ) (u : i∈Icc 1 80) :
    ∑ j ∈ Icc 1 80, ∑ x : K, x^(240-y)*(c i*x^i*(c j*x^j)) =
      -(c i*c (pivotMate y i)) := by
  have e := mem_Icc.mp u
  have d (j : ℕ) (v : j∈Icc 1 80) :
      ∑ x : K, x^(240-y)*(c i*x^i*(c j*x^j)) =
        if j=pivotMate y i then -(c i*c j) else 0 := by
    have t := mem_Icc.mp v
    have f (x : K) : x^(240-y)*(c i*x^i*(c j*x^j)) =
        c i*c j*x^(240-y+i+j) := by rw [pow_add,pow_add];ring
    simp only [f,← mul_sum]
    rw [pivot_power_sum q (by omega)]
    simp only [show 80∣240-y+i+j ↔ j=pivotMate y i by unfold pivotMate;omega]
    split <;> simp
  rw [sum_congr rfl d,sum_ite_eq',if_pos (pivot_mate y i)]

theorem pivot_square_read (q : Fintype.card K=81) (c : ℕ → K) (a : y≤160) :
    ∑ x : K, x^(240-y)*(pivotPoly c x)^2 =
      -(∑ i ∈ Icc 1 80, c i*c (pivotMate y i)) := by
  simp only [pivotPoly,sq,Finset.sum_mul,mul_sum]
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  refine Eq.trans ?_ (pivot_pair_read q c a i hi)
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun x _ => by rw [mul_comm (c j*x^j)]))

theorem pivot_closed (q : Fintype.card K=81) (c : ℕ → K)
    (p : ∀ x, (pivotPoly c x)^3=pivotPoly c x) : PivotClosed c := by
  intro i hi
  have r := mem_Icc.mp hi
  have d := mem_Icc.mp (pivot_cube i)
  have e := congrArg (fun z : K => z^3) (pivot_read q c hi)
  change (∑ x : K, x^(240-i)*pivotPoly c x)^3=(-c i)^3 at e
  rw [sum_pow_char] at e
  have z (x : K) : (x^(240-i)*pivotPoly c x)^3=x^(240-pivotCube i)*pivotPoly c x := by
    rw [mul_pow,p x,← pow_mul,
      pivot_eq_power q x (by omega : 0<(240-i)*3) (by omega : 0<240-pivotCube i)
        (by unfold pivotCube;omega)]
  simp only [z] at e
  rw [pivot_read q c (pivot_cube i)] at e
  rw [← neg_eq_zero,e]
  simp

end FormalResearch.Discrete.Tight.Packed
