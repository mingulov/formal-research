import FormalResearch.Discrete.FanRampUpper

/-!
# A main block and tag blocks of width equal to the final degree

Rounding down the main block never increases its power term.
Rounding up a tag costs at most h/k on a gap of h leaves.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {u q x : ℝ} {S T d k h : ℕ}

theorem ramp_main (hk : 2 ≤ k) (s : S = ⌊corner k*k⌋₊) (a : u = S/(k:ℝ)) :
    S < k ∧ 0 ≤ u ∧ u ≤ corner k ∧ corner k - 1/k ≤ u := by
  obtain ⟨p,l,_⟩ := corner_spec hk
  have y : 0 < (k:ℝ) := by positivity
  have f : (S:ℝ) ≤ corner k*k := s ▸ Nat.floor_le (by positivity)
  have g : corner k*k < S+1 := by rw [s]; exact Nat.lt_floor_add_one _
  refine ⟨Nat.cast_lt.mp (f.trans_lt (mul_lt_of_lt_one_left y l)),
    by rw [a]; positivity,by rw [a,div_le_iff₀ y]; exact f,?_⟩
  rw [a,le_div_iff₀ y,sub_mul,div_mul_cancel₀ _ y.ne']
  linarith

theorem ramp_tag (hk : 2 ≤ k) (n : 0 ≤ x) (t : T = gridTag x k) (b : q = T/(k:ℝ)) :
    1 ≤ T ∧ x < q ∧ q ≤ x + 1/k := by
  have y : 0 < (k:ℝ) := by positivity
  refine ⟨by rw [t,gridTag]; omega,by rw [b,t]; exact grid_tag_above (by omega) _,?_⟩
  rw [b,t,gridTag,div_le_iff₀ y,Nat.cast_add,Nat.cast_one,add_mul,div_mul_cancel₀ _ y.ne']
  exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem ramp_tag_cost (l : x ≤ q) (n : 0 ≤ x) (s : q ≤ 1) (g : q ≤ x+1/k)
    (h : ℕ) : q^h ≤ x^h+h/k := by
  have z := n.trans l
  have m := tangent z n h
  have y := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=h-1) z s)
    (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  have w := mul_le_mul_of_nonneg_right y (sub_nonneg.mpr l)
  have a := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  rw [div_eq_mul_inv] at a ⊢
  linarith only [m,w,a]

theorem ramp_test (hk : 2 ≤ k) (j : k = d+h) (n : 0 ≤ x) (u₀ : 0 ≤ u)
    (a : u ≤ corner k) (s : corner k-1/k ≤ u)
    (l : x ≤ q) (t : q ≤ u) (g : q ≤ x+1/k) :
    jumpTest u q d k ≤ retained k+((h:ℝ)+2)/k+x^h := by
  have w := ramp_tag_cost l n ((t.trans a).trans (corner_spec hk).2.1.le) g h
  have m := pow_le_pow_left₀ u₀ a k
  have f := pow_le_pow_left₀ (n.trans l) (t.trans a) k
  have y : corner k^k ≤ 1/k := by
    rw [le_div_iff₀ (by positivity : 0 < (k:ℝ)),mul_comm,corner_mass hk]
    exact (corner_spec hk).2.1.le
  rw [jumpTest,show k-d=h by omega,retained]
  rw [add_div,show (2:ℝ)/k = 1/k + 1/k by ring]
  linarith only [w,m,f,y,s]

end FormalResearch.Discrete.Paths.Fan
