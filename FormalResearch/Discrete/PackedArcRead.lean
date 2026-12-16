import FormalResearch.Discrete.PackedArcPower

/-!
# Projecting the polynomial and its square onto the multiplicative characters
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {m y : ℕ}

def arcPoly (c : ℕ → K) (x : K) := ∑ i ∈ Icc 1 728, c i*x^i

theorem arc_read (q : Fintype.card K=729) (c : ℕ → K) (a : m∈Icc 1 728) :
    ∑ x : K, x^(2184-m)*arcPoly c x = -c m := by
  have p := mem_Icc.mp a
  simp only [arcPoly,mul_sum]
  rw [sum_comm]
  have d (i : ℕ) (u : i∈Icc 1 728) :
      ∑ x : K, x^(2184-m)*(c i*x^i) = if i=m then -c i else 0 := by
    have e := mem_Icc.mp u
    simp only [mul_left_comm _ (c i),← pow_add,← mul_sum]
    rw [arc_power_sum q (by omega)]
    simp only [show 728∣2184-m+i ↔ i=m by omega]
    split <;> simp
  rw [sum_congr rfl d,sum_ite_eq',if_pos a]

theorem arc_pair_read (q : Fintype.card K=729) (c : ℕ → K) (a : y≤1456)
    (i : ℕ) (u : i∈Icc 1 728) :
    ∑ j ∈ Icc 1 728, ∑ x : K, x^(2184-y)*(c i*x^i*(c j*x^j)) =
      -(c i*c (arcMate y i)) := by
  have e := mem_Icc.mp u
  have d (j : ℕ) (v : j∈Icc 1 728) :
      ∑ x : K, x^(2184-y)*(c i*x^i*(c j*x^j)) =
        if j=arcMate y i then -(c i*c j) else 0 := by
    have t := mem_Icc.mp v
    have f (x : K) : x^(2184-y)*(c i*x^i*(c j*x^j)) =
        c i*c j*x^(2184-y+i+j) := by rw [pow_add,pow_add];ring
    simp only [f,← mul_sum]
    rw [arc_power_sum q (by omega)]
    simp only [show 728∣2184-y+i+j ↔ j=arcMate y i by unfold arcMate;omega]
    split <;> simp
  rw [sum_congr rfl d,sum_ite_eq',if_pos (arc_mate y i)]

theorem arc_square_read (q : Fintype.card K=729) (c : ℕ → K) (a : y≤1456) :
    ∑ x : K, x^(2184-y)*(arcPoly c x)^2 =
      -(∑ i ∈ Icc 1 728, c i*c (arcMate y i)) := by
  simp only [arcPoly,sq,Finset.sum_mul,mul_sum]
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  refine Eq.trans ?_ (arc_pair_read q c a i hi)
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun x _ => by rw [mul_comm (c j*x^j)]))

theorem arc_closed (q : Fintype.card K=729) (c : ℕ → K)
    (p : ∀ x, (arcPoly c x)^3=arcPoly c x) : ArcClosed c := by
  intro i hi
  have r := mem_Icc.mp hi
  have d := mem_Icc.mp (arc_cube i)
  have e := congrArg (fun z : K => z^3) (arc_read q c hi)
  change (∑ x : K, x^(2184-i)*arcPoly c x)^3=(-c i)^3 at e
  rw [sum_pow_char] at e
  have z (x : K) : (x^(2184-i)*arcPoly c x)^3=x^(2184-arcCube i)*arcPoly c x := by
    rw [mul_pow,p x,← pow_mul,
      arc_eq_power q x (by omega : 0<(2184-i)*3) (by omega : 0<2184-arcCube i)
        (by unfold arcCube;omega)]
  simp only [z] at e
  rw [arc_read q c (arc_cube i)] at e
  rw [← neg_eq_zero,e]
  simp

end FormalResearch.Discrete.Tight.Packed
