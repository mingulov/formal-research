import FormalResearch.Discrete.FanPortion

/-!
# A finite upper bound in the high-density logarithmic range

For narrow enough rectangles the normalizer retains the improved
logarithmic rate after scaling down with the missing density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem spike_normal (hs : 1 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R)
    (pl : Paths.density p R < 1) (hη : 0 < η) (h : η ≤ 1)
    (g : 1 < η * scaleLoss d (Paths.density p R))
    (thin : 2 * portion d (Paths.density p R) η ≤
      stepAt U.card (Paths.density p R) * (edgeTol U.card η ^ 2)^U.card) :
    portion d (Paths.density p R) η * baseAt p R U ≤
      (1+3*η)*stepAt U.card (Paths.density p R) * normal d p R U := by
  let a := stepAt U.card (Paths.density p R)
  let W := portion d (Paths.density p R) η
  let Z := normal d p R U
  have ap : 0 < a := step_pos _ hp pl
  have zp : 0 < Z := normal_pos hd hp U
  obtain ⟨pw,b,w⟩ := portion_bounds hd hp pl hη h g
  change 0 < W at pw
  change W ≤ 1 at w
  change W * baseAt p R U ≤ (1+3*η)*a*Z
  rcases le_total Z ((edgeTol U.card η ^ 2)^U.card) with small|large
  · have c := spike_mass hs hp pl hη h d small
    let f (x : I → V) := spike η a (ratioAt p R U x)
    have z : (iid I (p 1)).av (fun x => ratioAt p R U x-1+W) ≤
        (iid I (p 1)).av (fun x => (1+2*η)*a*loadAt d p R U x + U.card*a*f x) :=
      Law.av_le _ fun x => spike_clip hd hp pl hη h g (ratio_nonneg _ _ _ x)
        (ratio_ceiling hp U x)
    rw [Law.av_add,Law.av_sub,ratio_mean,Law.av_const,Law.av_const,Law.av_add,
      Law.av_scale,Law.av_scale] at z
    have e : U.card*a*edgeTol U.card η = η*a := by unfold edgeTol; field_simp
    have y : U.card*a*(iid I (p 1)).av f ≤ η*a*Z := by
      rw [← e,mul_assoc ((U.card:ℝ)*a) (edgeTol U.card η) Z]
      exact mul_le_mul_of_nonneg_left c (by positivity)
    have t := mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr (base_ge hp U))
    unfold Z normal at *
    linarith only [t,y,z]
  have e : 2*W ≤ a*Z := thin.trans (mul_le_mul_of_nonneg_left large ap.le)
  have f : baseAt p R U-1 ≤ Z := base_le hd p R U
  have q : W ≤ η*a := b.trans (mul_le_mul_of_nonneg_left (step_ge U.card hp pl) hη.le)
  linarith only [pw,e,mul_le_mul_of_nonneg_left f pw.le,mul_le_mul_of_nonneg_right q zp.le,
    mul_nonneg (mul_nonneg hη.le ap.le) zp.le]

theorem spike_price (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1) (g : 1 < η * scaleLoss d P)
    (thin : 2 * portion d P η ≤ stepAt s P * (edgeTol s η ^ 2)^s) :
    priceAt s d P * portion d P η ≤ (1+3*η)*stepAt s P := by
  have ap := step_pos s hp pl
  have pw := (portion_bounds hd hp pl hη h g).1
  let W := portion d P η / ((1+3*η)*stepAt s P)
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
  have cap : AtDensity (biclique s d) P W⁻¹ := by
    intro V _ p R e
    subst P
    apply rect_atomic_at r (by omega) hp (div_pos pw (by positivity))
    have z := spike_normal (by omega : 1 ≤ U.card) (by omega : 2 ≤ J.card) hp pl hη h
      (by rwa [j]) (by rwa [u,j])
    rw [u,j] at z
    rw [j]
    change W * baseAt p R U ≤ _
    unfold W
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (normal d p R U)]
    exact z
  have z := optimumAt_le cap hp pl.le
  rw [show W⁻¹ = (1+3*η)*stepAt s P / portion d P η from inv_div _ _,le_div_iff₀ pw] at z
  exact z

end FormalResearch.Discrete.Paths.Fan
