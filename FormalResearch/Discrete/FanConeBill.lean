import FormalResearch.Discrete.FanJointRobust

/-!
# A ratio bound in terms of surviving center mass

Track the mixed row bill backward from the last extension. Instead
of counting the number of low rows, charge their total prior mass
against the mass above the mean.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_row {I E : Type} [Fintype I] [DecidableEq I] {i : I} {J : Finset I}
    {L : Pattern 2 I E} {ν : Law (Assignment 2 I V)} {z : V → ℝ}
    (r : Rectangle L {i} J) (c : J.card = d+h)
    (hd : 2 ≤ d) (hp : 0 < P) (e : Paths.density p R = P)
    (s : WideStart p R P d z) (f : WideFlow L i p R P z h W ν) (v : V) :
    z v ≤ (p 1).p v / P * tagRatio p R P v ^ d := by
  rcases (wide_nonneg p R hp v).eq_or_lt with l|l
  · have g := s.row v
    rw [← l,zero_pow (by omega : d ≠ 0)] at g ⊢
    rwa [mul_zero]
  have w : W ≤ 1 := (inverse_feasible (A:=L) (w:=p) (G:=R) f.pos
    ⟨ν,f.valid,by rw [e]; exact f.pay⟩).trans (inverse_price_bound _ _ _).2
  have g := tag_clipped r hp f.pos w f.valid f.pay v
  rw [← center_prob_eq,f.tracked,c,pow_add,← mul_assoc] at g
  exact (le_of_mul_le_mul_right g (pow_pos l _)).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg l.le _))

theorem cone_charge (hk : d ≤ k) (t : 0 < m) (b : 0 ≤ B)
    (y₀ : 0 ≤ y) (x₀ : 0 ≤ x) (w : x ≤ y*q^d)
    (f : m*q^d ≤ B*(1+m*q^k)) :
    x ≤ y*(B/m) + B*(x*q^(k-d)) := by
  by_cases h : 0 ≤ 1-B*q^(k-d)
  · have g := mul_le_mul_of_nonneg_right w h
    have r : q^d*(1-B*q^(k-d)) ≤ B/m := by
      rw [le_div_iff₀ t]
      have i : q^k = q^d*q^(k-d) := by rw [← pow_add,Nat.add_sub_cancel' hk]
      rw [i] at f
      linarith only [f]
    linarith only [g,mul_le_mul_of_nonneg_left r y₀]
  linarith only [mul_nonpos_of_nonneg_of_nonpos x₀ (not_le.mp h).le,
    mul_nonneg y₀ (div_nonneg b t.le)]

theorem cone_low_total (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :
    (∑ i ∈ wideLow p R P, (p 1).p i) = 1-surviving p R P := by
  rw [eq_sub_iff_add_eq,wideLow,surviving,highMass,sum_filter,← sum_add_distrib,← (p 1).total]
  apply sum_congr rfl
  intro i _
  rw [highWeight]
  rcases le_or_gt P (rowMass p R i) with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h),zero_add]
  rw [if_neg (not_le.mpr h),if_pos h,add_zero]

end FormalResearch.Discrete.Paths.Fan
