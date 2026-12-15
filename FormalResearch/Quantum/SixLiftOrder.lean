import FormalResearch.Quantum.SixLift

/-!
# Componentwise bounds without dependence assumptions

The two mixed rows use negative and positive coefficients.\nTheir opposite endpoints must be selected independently.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


variable {t x v l m u w V W A B F G : ℝ}

theorem coord_order (p : 0 < t) (q : t < 1) (a : 0 ≤ l) (b : l ≤ m) :
    (1-t)*l ≤ (1-t)*m ∧ alphaCap t l ≤ alphaCap t m ∧
    betaCap t m ≤ betaCap t l ∧ rhoCap t l ≤ rhoCap t m := by
  have h := h_pos p.le
  have i : alphaCap t l ≤ alphaCap t m := by
    unfold alphaCap
    gcongr
  have j : betaCap t m ≤ betaCap t l := by
    unfold betaCap
    gcongr
  exact ⟨mul_le_mul_of_nonneg_left b (by linarith),i,j,by unfold rhoCap; linarith⟩

theorem extra_order (p : 0 < t) (a : 0 ≤ u) (b : u ≤ V) (c : W ≤ w)
    (d : 0 ≤ A) (e : A ≤ F) (f : G ≤ B) :
    extra0 t u w A B ≤ extra0 t V W F G ∧ extra1 t u w A B ≤ extra1 t V W F G := by
  have h := mul_le_mul b e d (a.trans b)
  have i := mul_le_mul_of_nonneg_right c p.le
  unfold extra0 extra1
  constructor <;> linarith

theorem ChartRange.lift_order (a : ChartRange t x) (q : Pair t v) {i : ℕ}
    (lo : 1 ≤ i) (hi : i ≤ 8) :
    liftedEdge t x (-1) i ≤ liftAt t v i ∧ liftAt t v i ≤ liftedEdge t x 1 i := by
  have p := a.pos
  have b := a.bracket q
  have n := (a.knot_pos gNumerators.1).le
  have g : 0 ≤ dualRise t v := n.trans b.1
  obtain ⟨v₁,d₁,e₁,r₁⟩ := coord_order p a.hi n b.1
  obtain ⟨v₂,d₂,e₂,r₂⟩ := coord_order p a.hi g b.2
  rw [← dualRise_eq a.hi v] at v₁ v₂
  rw [← q.alpha p a.hi] at d₁ d₂
  rw [← q.beta p a.hi] at e₁ e₂
  rw [← q.rho p a.hi] at r₁ r₂
  have o := a.apos (Or.inl rfl)
  have f := extra_order p (mul_nonneg (sub_pos.mpr a.hi).le n) v₁ v₂ o d₁ e₁
  have h := extra_order p q.y0 v₂ v₁ (o.trans d₁) d₂ e₂
  have r := a.rpos (Or.inl rfl)
  have z := q.ratio_pos
  interval_cases i <;> simp only [liftedEdge,liftAt,knot_neg_neg]
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨v₁,v₂⟩
  · exact ⟨d₁,d₂⟩
  · exact ⟨e₂,e₁⟩
  · exact ⟨f.1,h.1⟩
  · exact ⟨f.2,h.2⟩
  · exact ⟨div_le_div_of_nonneg_left zero_le_one z r₂,div_le_div_of_nonneg_left zero_le_one r r₁⟩
  · exact ⟨div_le_div_of_nonneg_left p.le z r₂,div_le_div_of_nonneg_left p.le r r₁⟩

theorem shade_pos (a : 0 ≤ x) : 0 < shade x 0 := by
  simp only [shade,chartX,chart,val_add,val_mul,val_pow,val_X]
  repeat rw [val_num]
  norm_num
  positivity

theorem shade_both {i : ℕ} (a : i ≤ 8) :
    certified (2999999*chartX 0-1500000*chartX i) ∧
    certified (2999999*chartX 0+1500000*chartX i) := by
  interval_cases i <;> decide +kernel

theorem shade_size (a : 0 ≤ x) {i : ℕ} (b : i ≤ 8) :
    1500000*|shade x i| ≤ 2999999*shade x 0 := by
  have h := certified.nonneg (shade_both b).1 a
  have g := certified.nonneg (shade_both b).2 a
  simp only [val_sub,val_add,val_mul] at h g
  repeat rw [val_num] at h
  repeat rw [val_num] at g
  norm_num at h g
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 1500000),← abs_mul,abs_le]
  unfold shade
  constructor <;> linarith


end FormalResearch.Quantum.Renyi.Lower.Six
