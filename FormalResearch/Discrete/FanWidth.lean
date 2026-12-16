import FormalResearch.Discrete.FanAsymptotic

/-!
# The sharp scalar estimate in the two-weight construction

Keeping both dimensions gives an intercept factor depending on
(s−1)(d−1), rather than using only the worst width s=2.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def width (s d : ℕ) := (s-1)*(d-1)
def shape (n : ℕ) := (((n-1:ℕ):ℝ) / n)^(n-1)

theorem width_pos (hs : 2 ≤ s) (hd : 2 ≤ d) : 1 ≤ width s d :=
  Nat.mul_pos (by omega) (by omega)

theorem shape_bounds (h : 1 ≤ n) : 0 < shape n ∧ shape n ≤ 1 := by
  by_cases e : n = 1
  · simp [shape,e]
  have a : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have b : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast (show n-1 ≤ n by omega)
  exact ⟨pow_pos (div_pos a (by positivity)) _,pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr b)⟩

theorem weighted_product (hx : 0 < x) (hy : 0 < y)
    (h : (d:ℝ)*x + n*y ≤ (d:ℝ) + n) : x^d*y^n ≤ 1 := by
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_one]
  linarith only [h,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hy) (Nat.cast_nonneg n)]

theorem width_peak (hn : 1 ≤ n) (hd : 2 ≤ d) (hx : 0 < x) (hy : 0 < y)
    (h : ((d:ℝ)-1)*x + n*y = ((d:ℝ)-1) + n) :
    x^d*y^(n-1) ≤ ((d:ℝ)/(d-1))^d * shape n := by
  have g : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have u := sub_pos.mpr g
  by_cases e : n = 1
  · subst n
    norm_num [shape] at h ⊢
    exact pow_le_pow_left₀ hx.le ((le_div_iff₀ u).mpr (by linarith)) _
  have f : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  let A := (d:ℝ)/(d-1)
  let B := ((n-1:ℕ):ℝ)/n
  have ap : 0 < A := by unfold A; positivity
  have bp : 0 < B := by unfold B; positivity
  have a : (d:ℝ)*(x/A) = ((d:ℝ)-1)*x := by unfold A; field_simp
  have b : ((n-1:ℕ):ℝ)*(y/B) = n*y := by unfold B; field_simp
  have j := weighted_product (d:=d) (n:=n-1) (div_pos hx ap) (div_pos hy bp) (by
    rw [a,b,h,Nat.cast_sub hn,Nat.cast_one]; linarith)
  rw [div_pow x A,div_pow y B,div_mul_div_comm,div_le_one (by positivity)] at j
  exact j

theorem width_identity (hs : 2 ≤ s) (hd : 2 ≤ d) :
    d + (width s d - 1) = s*(d-1) := by
  have w := width_pos hs hd
  rw [show s*(d-1) = width s d+(d-1) by
    unfold width
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ s)]]
  omega

def light (s : ℕ) (u : ℝ) := (1+s*(u-1))/u^s

theorem light_pos (s : ℕ) (h : 1 ≤ x) : 0 < light s x := by
  have p := sub_nonneg.mpr h
  unfold light
  positivity

theorem light_le (s : ℕ) (h : 1 ≤ x) : light s x ≤ 1 := by
  have a := tangent (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans h) s
  rw [light,div_le_one (by positivity)]
  simp only [one_pow,mul_one] at a
  linarith

theorem light_bound (hs : 2 ≤ s) (hd : 2 ≤ d) (h : 1 ≤ x) :
    (light s x)^d * x^s ≤ ((d:ℝ)/(d-1))^d * shape (width s d) := by
  have b := width_identity hs hd
  have xp : 0 < x := by positivity
  have up : 0 ≤ x-1 := by linarith
  let f := 1+s*(x-1)
  have fpos : 0 < f := by unfold f; positivity
  have j := width_peak (width_pos hs hd) hd (div_pos fpos xp) (inv_pos.mpr xp) (by
    simp only [width,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one,f]
    field_simp; ring)
  refine le_trans (le_of_eq ?_) j
  change (f/x^s)^d * x^s = _
  rw [div_pow,div_pow f x,inv_pow,← one_div,div_mul_div_comm,mul_one,← pow_add,b,
    ← pow_mul,show s*d = s*(d-1)+s by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ d)],
    pow_add]
  field_simp

end FormalResearch.Discrete.Paths.Fan
