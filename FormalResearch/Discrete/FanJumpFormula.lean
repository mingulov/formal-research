import FormalResearch.Discrete.FanJumpDiagonal

/-!
# An exact price from a disjoint system of representatives

If each row has a dedicated letter of mass at least the smaller
of its degree and the edge density, all clipped row tests match.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}

def tagBill (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (d : ℕ) (v : V) :=
  tagWeight p P v * tagRatio p R P v ^ d

def Dedicated (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :=
  (∀ v, hit R v v) ∧ ∀ v, P * tagRatio p R P v ≤ (p 0).p v

theorem bill_pos (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (hp : 0 < P) (d : ℕ) (v : V) : 0 ≤ tagBill p R P d v :=
  mul_nonneg (le_min zero_le_one (div_nonneg ((p 1).nn v) hp.le))
    (pow_nonneg (le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le)) _)

theorem bill_terms (hp : 0 < P) (t : Dedicated p R P) {a : ℝ}
    (v : V) (l : a ≤ tagBill p R P d v) {n : ℕ} (h : n ≤ d) :
    P^n*a ≤ (p 0).p v^n ∧ P^(n+1)*a ≤ (p 1).p v * (p 0).p v^n := by
  let q := tagRatio p R P v
  have z : 0 ≤ q := le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le)
  have f : q ≤ 1 := min_le_left _ _
  have g : P^n*q^d ≤ (p 0).p v ^ n := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z f h) (pow_nonneg hp.le n)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hp.le z) (t.2 v) _
  have b : 0 ≤ tagWeight p P v := le_min zero_le_one (div_nonneg ((p 1).nn _) hp.le)
  have y : P^n*a ≤ tagWeight p P v * (p 0).p v ^ n := by
    refine (mul_le_mul_of_nonneg_left l (pow_nonneg hp.le n)).trans ?_
    rw [tagBill,mul_left_comm]
    exact mul_le_mul_of_nonneg_left g b
  refine ⟨y.trans (mul_le_of_le_one_left (pow_nonneg ((p 0).nn v) _) (min_le_left _ _)),?_⟩
  rw [pow_succ',mul_assoc]
  refine (mul_le_mul_of_nonneg_left y hp.le).trans ?_
  rw [← mul_assoc,mul_comm P]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp (min_le_right _ _))
    (pow_nonneg ((p 0).nn v) _)

theorem bill_upper (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    starMass d p R ≤ ∑ v, tagBill p R P d v := by
  obtain ⟨w,_,ν,u,t⟩ := single_price hd hp pl e
  rw [e] at t
  let i : Fin 1 ⊕ Fin 1 × Fin d := Sum.inl 0
  let μ := ν.map (fun x => x 1 i)
  have b (v : V) : starMass d p R * μ.p v ≤ tagBill p R P d v := by
    have r := tag_clipped (Fan.one_copy (show 0 < d by omega)) hp w
      (star_copy_value hd hp pl e).2.1 u t v
    rw [copies_active] at r
    exact r
  simpa only [← mul_sum,Law.total,mul_one] using sum_le_sum (s:=univ) (fun v _ => b v)

theorem bill_exact (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Dedicated p R P) :
    starMass d p R = min 1 (∑ v, tagBill p R P d v) := by
  have a := (single_price hd hp pl e).1
  have h := bill_upper hd hp pl e
  refine le_antisymm (le_min (star_copy_value hd hp pl e).2.1 h) ?_
  let B := ∑ v, tagBill p R P d v
  have u : 0 < B := a.trans_le h
  let w (v : V) := tagBill p R P d v * (min 1 B / B)
  have z (v : V) : 0 ≤ w v :=
    mul_nonneg (bill_pos p R hp _ _) (div_nonneg (le_min zero_le_one u.le) u.le)
  have b (v : V) : w v ≤ tagBill p R P d v :=
    mul_le_of_le_one_right (bill_pos p R hp _ _) ((div_le_one u).mpr (min_le_right _ _))
  have g : ∑ v, w v = min 1 B := by unfold w; rw [← sum_mul]; exact mul_div_cancel₀ _ u.ne'
  change min 1 B ≤ _
  rw [← g]
  apply inverse_feasible (by rw [g]; exact lt_min one_pos u)
  apply star_prepaid (Fan.one_copy (show 0 < d by omega)) hp pl
    (by rw [g]; exact lt_min one_pos u) e
  apply diagonal_prepaid p R _ t.1 z (g.trans_le (min_le_left _ _))
  · intro v n r
    rw [copies_active] at r
    exact (bill_terms hp t v (b v) r).1
  intro v n r
  rw [copies_active] at r
  exact (bill_terms hp t v (b v) r).2

end FormalResearch.Discrete.Paths.Fan
