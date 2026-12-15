import FormalResearch.Discrete.FanDegreeGap

/-!
# Keeping the earlier prior fixed: the premium inequality

After normalizing degree by p, x is total surplus over the high
rows. Either Bernoulli pays for it outright, or a tangent at the
universal-high test controls every permitted amount of surplus.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


theorem premium_tangent (hd : 2 ≤ d) (lp : 0 < L)
    (n : 0 ≤ q) (l : q ≤ 1) (u : 0 ≤ Q)
    (g : 0 ≤ a-z) (h : Q-q = r*(a-z)/L)
    (bn : 0 ≤ B) (large : L ≤ d*r*B) :
    (a-z)*q^d ≤ B * (Q^d-q^d) := by
  have t := mul_le_mul_of_nonneg_left (tangent n u d) bn
  rw [h] at t
  refine le_trans ?_ t
  have k : q*L ≤ d*r*B := (mul_le_of_le_one_left lp.le l).trans large
  have j := mul_le_mul_of_nonneg_right k (mul_nonneg g (pow_nonneg n (d-1)))
  have e : q^d = q * q^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [e]
  field_simp
  linarith only [j]

theorem premium_bound (hd : 2 ≤ d) (lp : 0 < L) (ap : a < P)
    (zn : 0 ≤ z) (za : z ≤ a) (qn : 0 ≤ q) (ql : q ≤ 1) (u : q ≤ Q) (ul : Q ≤ 1)
    (xq : Q = 1-x/L) (rq : q = 1-r*a/L)
    (cost : z = d*x ∨ x = r*z) :
    min P (a + min L P * q^d) ≤ a + min L (P-a+z) * Q^d := by
  have bn := add_nonneg (sub_nonneg.mpr ap.le) zn
  have nn := qn.trans u
  rcases le_total L (P-a+z) with lo|lo
  · rw [min_eq_left lo]
    exact (min_le_right _ _).trans (add_le_add_right
      (mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ qn u _) (pow_nonneg qn _) lp.le) _)
  rw [min_eq_right lo]
  rcases le_or_gt ((d:ℝ)*x*(P-a+z)) (z*L) with h|h
  · have f := at_least_one_trial d nn ul
    have v : d*(1-Q)*(P-a+z) ≤ z := by
      rw [xq,sub_sub_cancel,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ lp]
      exact h
    refine (min_le_left _ _).trans ?_
    linarith only [v,mul_le_mul_of_nonneg_right f.2 bn]
  rcases cost with c|c
  · rw [← c] at h
    exact (h.not_ge (mul_le_mul_of_nonneg_left lo zn)).elim
  have lt : (d:ℝ)*r*(P-a+z) ≥ L := by
    rw [c] at h
    rcases zn.eq_or_lt with k|k
    · simp [← k] at h
    · apply le_of_mul_le_mul_left _ k
      linarith only [h]
  have t := premium_tangent hd lp qn ql nn (sub_nonneg.mpr za)
    (show Q-q = r*(a-z)/L by rw [xq,rq,c]; ring) bn lt
  refine (min_le_right _ _).trans ?_
  linarith only [t,mul_le_mul_of_nonneg_right (min_le_right L P) (pow_nonneg qn d)]
end FormalResearch.Discrete.Paths.Fan
