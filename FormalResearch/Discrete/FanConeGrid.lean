import FormalResearch.Discrete.FanConeUpper

/-!
# Rounding the two degrees together

Choose the first power of Q below the continuous starting target and
take one more step. The extra step absorbs rounding down the dilation,
even when the numerator and denominator of the budget are huge.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_round (hd : 0 < d) (hk : d < k) (t : 0 < q) (l : q < 1)
    (a : 0 < u) (b : u < 1) :
    ∃ D K : ℕ, 2 ≤ D ∧ D ≤ K ∧ d*K ≤ k*D ∧
      q^2*u^d ≤ q^D ∧ q^K ≤ u^k := by
  have g : ∃ j : ℕ, q^j < u^d := exists_pow_lt_of_lt_one (pow_pos a d) l
  let j := Nat.find g
  have w : q^j < u^d := Nat.find_spec g
  have r : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at w
    exact w.not_ge (pow_le_one₀ a.le b.le)
  let D := j+1
  let K := k*D/d
  have f : D ≤ K := (Nat.le_div_iff_mul_le hd).mpr
    (by rw [Nat.mul_comm D d]; exact Nat.mul_le_mul_right _ hk.le)
  refine ⟨D,K,by unfold D; omega,f,Nat.mul_div_le _ _,?_,?_⟩
  · have c : u^d ≤ q^(j-1) := le_of_not_gt (Nat.find_min g (show j-1 < j by omega))
    refine (mul_le_mul_of_nonneg_left c (pow_nonneg t.le _)).trans_eq ?_
    rw [← pow_add,show 2+(j-1)=D by unfold D; omega]
  have z : j*k ≤ K*d := by
    have e : k*(j+1) < d*(K+1) := Nat.lt_mul_div_succ _ hd
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_comm k j,Nat.mul_comm d K] at e
    omega
  apply (pow_le_pow_iff_left₀ (pow_nonneg t.le K) (pow_nonneg a.le k) hd.ne').mp
  rw [← pow_mul,← pow_mul u,Nat.mul_comm k d,pow_mul u]
  refine (pow_le_pow_of_le_one t.le l.le z).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg t.le _) w.le _

theorem cone_small_arg (t : 0 < m) (hd : 0 < d) (hk : d < k)
    (g : 1 < coneModel m d k) : coneArg m d k < 1 := by
  by_contra! h
  have n := (cone_contact t hd hk).1
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h hk.le) t.le
  unfold coneModel at g
  dsimp only at g
  rw [one_lt_div (by positivity)] at g
  linarith only [f,g]

end FormalResearch.Discrete.Paths.Fan
