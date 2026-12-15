import FormalResearch.Discrete.FanRungTransition

/-!
# Normalizing the excess by the final price

Write F = 1 - 1/B. The power bound makes F at most
1 - exp(-log n/e), and every untruncated one-hole comparison
contributes exactly a complementary power times a load factor.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] [Nontrivial V] {d k e h : ℕ}
variable {x y a b n : ℝ}

def sweepRate (n : ℝ) (e : ℕ) := log n / e
def sweepScale (n : ℝ) (e : ℕ) := n^2 * sweepRate n e
def sweepCap (n : ℝ) (e : ℕ) := 1 - exp (-sweepRate n e)
def sweepUnit (n : ℝ) (e : ℕ) := max (1/n^2) (sweepCap n e)
def sweepCost (n : ℝ) (e : ℕ) := 1 + (tailLoad n e)⁻¹

def sweepPrice (V : Type) [Fintype V] [Nonempty V] (d k : ℕ) :=
  1 - (conePeak V d k)⁻¹

def sweepRatio (V : Type) [Fintype V] [Nonempty V] (d k e : ℕ) :=
  let n := (Fintype.card V:ℝ)
  sweepPrice V d k * sweepCost n e / sweepUnit n e

theorem sweep_pos (v : 2 ≤ n) (he : 0 < e) :
    0 < sweepRate n e ∧ 0 < sweepCap n e ∧ 0 < sweepUnit n e ∧ 0 < sweepCost n e := by
  have f : 0 < sweepRate n e := div_pos (log_pos (by linarith)) (by positivity)
  have g : 0 < sweepCap n e := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos f))
  have r : 0 < tailLoad n e := mul_pos (by linarith) (pow_pos (width_log v).1 _)
  exact ⟨f,g,g.trans_le (le_max_right _ _),add_pos one_pos (inv_pos.mpr r)⟩

theorem sweep_upper (V : Type) [Fintype V] [Nontrivial V]
    (hd : 2 ≤ d) (hk : d < k) (z : sliceGrid d k e) :
    sweepPrice V d k ≤ sweepCap (Fintype.card V) e := by
  have f := cone_finite V hd hk
  have w : 1 ≤ conePeak V d k := (le_max_left _ _).trans f.1
  have t := zero_lt_one.trans_le w
  have v : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V))
  have m := Real.log_le_log (pow_pos t _) f.2.2
  rw [log_pow,log_pow] at m
  have s : ((k-d:ℕ):ℝ)*e ≤ k := by exact_mod_cast slice_budget hk z
  have he : 0 < e := by
    have := z.2
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at this
    omega
  have l : log (conePeak V d k) ≤ sweepRate (Fintype.card V) e := by
    rw [sweepRate,le_div_iff₀ (by positivity),mul_comm]
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < k-d by omega) : (0:ℝ) < (k-d:ℕ))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right s (Real.log_nonneg w)).trans m
  rw [sweepPrice,sweepCap,exp_neg]
  exact sub_le_sub_left (inv_anti₀ t ((log_le_iff_le_exp t).mp l)) _

end FormalResearch.Discrete.Paths.Fan
