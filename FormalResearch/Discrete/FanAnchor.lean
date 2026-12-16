import FormalResearch.Discrete.FanBad

/-!
# A common anchor for all row sizes

Choose one column simultaneously large in mass and cheap in risk
for every tuple size up to k. The number of rows does not enter.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def budgetLoss (d k : ℕ) := 32*((d:ℝ)+1)*((k:ℝ)+1)^2
def cutoff (d k : ℕ) := (budgetLoss d k)⁻¹
def height (k : ℕ) := 1 - 1/(2*((k:ℝ)+1))

theorem budget_ge (d k : ℕ) : 1 ≤ budgetLoss d k := by
  unfold budgetLoss
  have a : (1:ℝ) ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (by simp)
  nlinarith only [a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg ((k:ℝ)+1))]

theorem cutoff_pos (d k : ℕ) : 0 < cutoff d k :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (budget_ge d k))

theorem height_lower (k : ℕ) : 1/2 ≤ height k := by
  have h : 1/(2*((k:ℝ)+1)) ≤ 1/2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) k)])
  unfold height
  linarith

theorem height_power (n : ℕ) (h : n ≤ k) : 1/2 ≤ height k ^ n := by
  have e : 1/(2*((k:ℝ)+1)) ≤ 1/2 := by
    have g := height_lower k
    unfold height at g
    linarith
  have z := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(2*((k:ℝ)+1))) by linarith) n
  rw [← sub_eq_add_neg] at z
  refine le_trans ?_ z
  have v : (n:ℝ) * (1/(2*((k:ℝ)+1))) ≤ 1/2 := by
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]
    field_simp
    linarith [(show (n:ℝ) ≤ (k:ℝ) by exact_mod_cast h)]
  linarith

theorem slack (d k : ℕ) :
    height k + (2/threshold d) * ((k:ℝ)*cutoff d k) < 1 := by
  unfold height threshold cutoff budgetLoss
  field_simp
  linarith [(Nat.cast_nonneg (α:=ℝ) k)]

def relative (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (y : V) :=
  column p R y / Paths.density p R

def expense (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (d k : ℕ) (y : V) :=
  ∑ i ∈ range k, relative p R y ^ (i+1) * risk p R (cutoff d k) (i+1) y

theorem av_relative (p : Fin 2 → Law V) {R : (Fin 2 → V) → Prop}
    (hp : 0 < Paths.density p R) : (p 0).av (relative p R) = 1 := by
  unfold relative
  simp_rw [div_eq_inv_mul]
  rw [Law.av_scale,column_mean,inv_mul_cancel₀ hp.ne']

theorem av_expense (p : Fin 2 → Law V) {R : (Fin 2 → V) → Prop}
    (hp : 0 < Paths.density p R) (d k : ℕ) :
    (p 0).av (expense p R d k) ≤ (k:ℝ)*cutoff d k := by
  unfold expense
  rw [av_sum]
  have e : (k:ℝ)*cutoff d k = ∑ _i ∈ range k, cutoff d k := by simp
  rw [e]
  apply sum_le_sum
  intro i _
  simp only [relative,div_pow]
  simp only [div_eq_inv_mul,mul_assoc]
  rw [Law.av_scale,inv_mul_le_iff₀ (pow_pos hp _),mul_comm]
  exact risk_bound p R (cutoff_pos _ _).le _

theorem exists_credit (p : Fin 2 → Law V) {R : (Fin 2 → V) → Prop}
    (hp : 0 < Paths.density p R) (d k : ℕ) :
    ∃ y, height k + (2 / threshold d) * expense p R d k y < relative p R y := by
  by_contra! h
  have z := (p 0).av_le h
  rw [av_relative _ hp,Law.av_add,Law.av_const,Law.av_scale] at z
  exact (slack d k).not_ge (z.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (av_expense p hp d k) (div_nonneg (by norm_num)
      (threshold_pos d).le)) _))

theorem good_anchor (p : Fin 2 → Law V) {R : (Fin 2 → V) → Prop}
    (hp : 0 < Paths.density p R) (d k : ℕ) :
    ∃ y, height k * Paths.density p R ≤ column p R y ∧
      ∀ n : ℕ, 0 < n → n ≤ k → risk p R (cutoff d k) n y ≤ threshold d := by
  obtain ⟨y,h⟩ := exists_credit p hp d k
  let s := relative p R y
  let b := expense p R d k y
  have v : 0 ≤ s := div_nonneg (Law.mass_nonneg _ _) hp.le
  have a : 0 < threshold d := threshold_pos d
  have m (i : ℕ) (_ : i ∈ range k) :
      0 ≤ s^(i+1) * risk p R (cutoff d k) (i+1) y :=
    mul_nonneg (pow_nonneg v _) (risk_nn _ _ _ _ _)
  have f : 0 ≤ b := sum_nonneg m
  have ht := height_lower k
  change height k + (2/threshold d)*b < s at h
  have g : height k ≤ s := (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by norm_num) a.le) f)).trans h.le
  refine ⟨y,(le_div_iff₀ hp).mp g,?_⟩
  rintro (_|n) hn e
  · omega
  have j : s^(n+1)*risk p R (cutoff d k) (n+1) y ≤ b :=
    single_le_sum m (mem_range.mpr e)
  have t : 1/2 ≤ s^n := (height_power n (by omega : n ≤ k)).trans
    (pow_le_pow_left₀ (by linarith) g n)
  have z : (2/threshold d)*b ≤ s := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ a] at z
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t v)
    (risk_nn p R (cutoff d k) (n+1) y)
  rw [pow_succ] at j
  apply le_of_mul_le_mul_left _ (show 0 < s by linarith)
  linarith only [z,u,j]

end FormalResearch.Discrete.Paths.Fan
