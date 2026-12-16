import FormalResearch.Discrete.FanBridgeOffer
import FormalResearch.Discrete.FanDegreeCorners

/-!
# Scalar constraints at the clipping corner
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s : ℕ} {P m : ℝ}

theorem brush_corner (h : 2 ≤ s) :
    1/2 ≤ corner s ∧ 1 ≤ (s:ℝ)*(1-corner s) ∧
    3/2 ≤ (s:ℝ)*retained s ∧ retained s ≤ 3/4 := by
  obtain ⟨n,l,k⟩ := corner_spec h
  have p : 0 < (s:ℝ) := by positivity
  have a : (2:ℝ) ≤ s := by exact_mod_cast h
  have u : 1/2 ≤ corner s := by
    rcases h.eq_or_lt with e|e
    · subst s
      norm_num [corner]
    have v := corner_strict (by decide : 2 ≤ 2) e
    norm_num [corner] at v ⊢
    exact v.le
  have z := one_add_mul_le_pow (by linarith : -2 ≤ corner s-1) (s-1)
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,add_sub_cancel] at z
  have r : 1 ≤ (s:ℝ)*(1-corner s) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (s:ℝ)-1)
    linarith only [mul_le_mul_of_nonneg_left z p.le,k]
  have q := (clip_floor h (show (0:ℝ) ≤ 1/2 by norm_num)).trans (min_le_right _ _)
  have y := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h
  refine ⟨u,r,?_,by linarith only [q,y]⟩
  unfold retained
  linarith only [r,corner_mass h,u]

theorem brush_corner_four (h : 4 ≤ s) : 5/8 ≤ corner s := by
  have a : 5/8 ≤ corner 4 := by
    obtain ⟨n,_,v⟩ := corner_spec (by decide : 2 ≤ 4)
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 5/8) n.le (by decide : 3 ≠ 0)).mp
    norm_num at v
    linarith
  rcases h.eq_or_lt with e|e
  · exact e ▸ a
  exact a.trans (corner_strict (by decide) e).le

theorem brush_tangent (h : 2 ≤ s) (z : m ≤ 1) :
    retained s ≤ m + (1-m)^s := by
  have e := (clip_floor h (sub_nonneg.mpr z)).trans (min_le_right _ _)
  linarith only [e]

theorem brush_slope (h : 3 ≤ s) :
    2*corner s*retained s ≤ ((s:ℝ)-1)*(1-corner s) := by
  have b : 2 ≤ s := by omega
  obtain ⟨n,l,_⟩ := corner_spec b
  obtain ⟨u,v,_,r⟩ := brush_corner b
  rcases h.eq_or_lt with e|e
  · subst s
    have k := (corner_spec (by decide : 2 ≤ 3)).2.2
    norm_num at k
    have a : corner 3 ≤ 3/5 := by nlinarith
    have g := (clip_floor b (show (0:ℝ) ≤ 1/2 by norm_num)).trans (min_le_right _ _)
    norm_num at g ⊢
    nlinarith
  have a : (4:ℝ) ≤ s := by exact_mod_cast e
  have f : (s:ℝ)*retained s = s*(1-corner s)+corner s := by
    unfold retained
    linarith only [corner_mass b]
  have w : 0 ≤ 1-corner s := by linarith
  have k : retained s ≤ 2*(1-corner s) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ))
    linarith only [f,v,l]
  rcases le_or_gt (corner s) (3/4) with c|c
  · nlinarith only [mul_le_mul_of_nonneg_left k n.le,
      mul_le_mul_of_nonneg_right c w,mul_le_mul_of_nonneg_right a w]
  have t : (5:ℝ) ≤ s := by
    by_contra! g
    have d : s < 5 := by exact_mod_cast g
    have f : s = 4 := by omega
    subst s
    norm_num at v
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left k n.le,
    mul_le_mul_of_nonneg_right l.le w,mul_le_mul_of_nonneg_right t w]

end FormalResearch.Discrete.Paths.Fan
