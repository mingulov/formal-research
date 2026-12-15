import FormalResearch.Discrete.FanAllowance

/-!
# Two prices on one column

The modest weight preserves the earlier tangent inequality. The
boosted weight pays later pins using the smallest pinned degree.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def modest (s : ℕ) (P x : ℝ) := light s (max P x/P)
def boosted (s d : ℕ) (P x : ℝ) := ((max P x)^s)⁻¹ ^ ((d:ℝ)⁻¹)

theorem modest_spec (s : ℕ) (hp : 0 < P) (x : ℝ) :
    0 < modest s P x ∧ modest s P x ≤ 1 :=
  ⟨light_pos _ ((one_le_div hp).mpr (le_max_left _ _)),
   light_le _ ((one_le_div hp).mpr (le_max_left _ _))⟩

theorem modest_tangent (s : ℕ) (hp : 0 < P) (hx : 0 ≤ x) :
    1+s*(x/P-1) ≤ modest s P x * (x/P)^s := by
  rcases le_total x P with h|h
  · have a := tangent (by norm_num : (0:ℝ) ≤ 1) (div_nonneg hx hp.le) s
    simp [modest,max_eq_left h,light,div_self hp.ne']
    simp only [one_pow,mul_one] at a
    linarith
  rw [modest,max_eq_right h,light,div_mul_cancel₀ _ (pow_pos (div_pos (hp.trans_le h) hp) _).ne']

theorem boosted_price (s : ℕ) (hd : 2 ≤ d) (hp : 0 < P) (x : ℝ) :
    0 < boosted s d P x ∧ (boosted s d P x)^d = ((max P x)^s)⁻¹ := by
  have g : 0 < ((max P x)^s)⁻¹ := by positivity
  exact ⟨Real.rpow_pos_of_pos g _,Real.rpow_inv_natCast_pow g.le (by omega)⟩

theorem boosted_one (s d : ℕ) (hp : 0 < P) (pl : P ≤ 1) (h : x ≤ 1) :
    1 ≤ boosted s d P x := by
  apply Real.one_le_rpow _ (by positivity)
  exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ (by positivity) (max_le pl h))

theorem boosted_anti (s d : ℕ) (hp : 0 < P) (h : x ≤ y) :
    boosted s d P y ≤ boosted s d P x :=
  Real.rpow_le_rpow (by positivity)
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl h) _))
    (by positivity)

theorem weight_ratio (hs : 2 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (x : ℝ) :
    modest s P x ≤ slopeAt s d P * boosted s d P x := by
  obtain ⟨a,u⟩ := slope_spec hs hd hp
  obtain ⟨b,v⟩ := boosted_price s hd hp x
  apply (pow_le_pow_iff_left₀ (modest_spec s hp x).1.le (by positivity) (by omega : d ≠ 0)).mp
  rw [mul_pow,v,← div_eq_mul_inv,le_div_iff₀ (by positivity),u]
  have z := light_bound hs hd ((one_le_div hp).mpr (le_max_left P x))
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at z
  exact z

end FormalResearch.Discrete.Paths.Fan
