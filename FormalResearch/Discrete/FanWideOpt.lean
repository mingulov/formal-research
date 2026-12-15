import FormalResearch.Discrete.FanWideModel

/-!
# Maximizing the scalar ratio by one tangent inequality

The first contact point either exhausts the starting probability
or makes the slope vanish. Both cases use the same tangent.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {m q u c z a x : ℝ} {d k h : ℕ}

theorem wide_opt (b : 1 ≤ m) (hd : 2 ≤ d) (hk : d < k) (p : 0 ≤ q)
    (l : m*q^d ≤ 1) :
    m*q^d / (retained k+m*q^k) ≤ wideModel m d k := by
  let u := wideArg m d k
  let c := retained k
  have t := wide_arg b hd hk
  have n := zero_lt_one.trans_le b
  have g : 0 < c := (retained_spec (hd.trans hk.le)).1
  have y : 0 < u := t.pos
  have a : 0 ≤ (d*c-(k-d:ℕ)*m*u^k)*(u^d-q^d) := by
    rcases t.touch with j|j
    · exact mul_nonneg (sub_nonneg.mpr t.slope)
        (sub_nonneg.mpr (le_of_mul_le_mul_left (l.trans_eq j.symm) n))
    rw [show (k-d:ℕ)*m*u^k = d*c from j,sub_self,zero_mul]
  have r := wide_amgm (show 0 < d by omega) (show 0 < k-d by omega) y.le p
  rw [Nat.add_sub_cancel' hk.le] at r
  have v := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ m*u^d)
  have f : u^k = u^d*u^(k-d) := by rw [← pow_add,Nat.add_sub_cancel' hk.le]
  change m*q^d/(c+m*q^k) ≤ m*u^d/(c+m*u^k)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ n.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  rw [f] at a v ⊢
  linarith only [v,a]

theorem wide_opt_all (b : 1 ≤ m) (hd : 2 ≤ d) (hk : d < k) (p : 0 ≤ q) :
    min 1 (m*q^d) / (retained k+m*q^k) ≤ wideModel m d k := by
  rcases le_total (m*q^d) 1 with l|l
  · rw [min_eq_right l]
    exact wide_opt b hd hk p l
  have f := (retained_spec (hd.trans hk.le)).1
  have v := zero_lt_one.trans_le b
  obtain ⟨u,n,_,a⟩ := wide_choose zero_le_one b v (show 0 < d by omega)
  have z := wide_opt b hd hk n a.ge
  rw [← a] at z
  rw [min_eq_left l]
  refine le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_) z
  have j := le_of_mul_le_mul_left (a.symm.trans_le l) v
  have t := (pow_le_pow_iff_left₀ n p (by omega : d ≠ 0)).mp j
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n t _) v.le) _

end FormalResearch.Discrete.Paths.Fan
