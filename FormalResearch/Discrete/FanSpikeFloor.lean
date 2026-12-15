import FormalResearch.Discrete.FanSpikeCost

/-!
# Retuning the rare-flag lower bound

Balance the full ordinary pin against 1/X instead of 1/d,
where X=d(1−p) is the missing-degree scale.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem scale_permission (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (g : 1 < scaleLoss d P) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v^(s*d)/P^s = 1/scaleLoss d P ∧
      (s:ℝ)*(1-v)/(1-P*v) ≤ (log (scaleLoss d P)-log (P^s))/scaleLoss d P := by
  let L := log (scaleLoss d P)-log (P^s)
  let x := L/(s*(d:ℝ))
  have sp : 0 < (s:ℝ) := by positivity
  have gp := zero_lt_one.trans g
  have pn := sub_pos.mpr pl
  have lp : 0 < L := sub_pos.mpr ((log_neg (pow_pos hp _) (pow_lt_one₀ hp.le pl
    (by omega : s ≠ 0))).trans (log_pos g))
  have xp : 0 < x := by unfold x; positivity
  have u : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  refine ⟨exp (-x),exp_pos _,u,?_,?_⟩
  · rw [← exp_nat_mul,Nat.cast_mul,show (s:ℝ)*d * -x = log (P^s)-log (scaleLoss d P) from by
      unfold x L; field_simp; ring,exp_sub,exp_log gp,exp_log (pow_pos hp _)]
    field_simp
  have z : 1-exp (-x) ≤ x := by linarith only [add_one_le_exp (-x)]
  have b : 1-P ≤ 1-P*exp (-x) := sub_le_sub_left (mul_le_of_le_one_right hp.le u) _
  calc
    _ ≤ (s:ℝ)*x/(1-P) := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left z sp.le) (pn.le.trans b)).trans
        (div_le_div_of_nonneg_left (by positivity) pn b)
    _ = _ := by unfold x L scaleLoss; field_simp

theorem scale_lower (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (g : 1 < scaleLoss d P) :
    scaleLoss d P / (log (scaleLoss d P) - log (P^s) + 1) ≤ priceAt s d P := by
  obtain ⟨v,a,b,e,z⟩ := scale_permission hs hd hp pl g
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
  have k : AtDensity (biclique s d) P (loss d) := by
    intro W _ q F y
    simpa only [j] using at_density (rect_upper r (by omega)) hp q F y
  refine le_csInf ⟨_,k⟩ ?_
  intro C h
  change AtDensity (biclique s d) P C at h
  have t := repeated_mark_at h (U:=U) (J:=J) (fun i hi => by rw [r.2.2,if_pos hi])
    r.2.1 hp pl a.le b
  rw [u,j,e] at t
  have f := t.trans (mul_le_mul_of_nonneg_left (add_le_add_left z _)
    (zero_le_one.trans (at_least_one h hp pl.le)))
  rw [← add_div,← mul_div_assoc,le_div_iff₀ (zero_lt_one.trans g),one_mul] at f
  have pn := log_neg (pow_pos hp _) (pow_lt_one₀ hp.le pl (by omega : s ≠ 0))
  exact (div_le_iff₀ (by linarith [log_pos g])).mpr f

end FormalResearch.Discrete.Paths.Fan
