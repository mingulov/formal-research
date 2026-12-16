import FormalResearch.Discrete.FanSavings

/-!
# A uniform finite price inequality

For sufficiently many rows compared to the width the leading
intercept improves by a factor close to the missing density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem generic_price (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    1 ≤ priceAt s d P ∧ priceAt s d P ≤ loss d ∧
    (1-P)*d ≤ priceAt s d P * (chargeAt s d P + (1-P)) := by
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
  have a : AtDensity (biclique s d) P (loss d) := by
    intro W _ q F e
    simpa only [j] using (at_density (rect_upper r (by omega)) hp q F e)
  have x : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have f : 0 < chargeAt s d P + (1-P) := by
    have q := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s) (Real.log_neg hp pl).le
    unfold chargeAt
    linarith [Real.log_pos x]
  refine ⟨le_csInf ⟨_,a⟩ (fun _ g => at_least_one g hp pl.le),optimumAt_le a hp pl.le,?_⟩
  apply (div_le_iff₀ f).mp
  refine le_csInf ⟨_,a⟩ ?_
  intro C h
  change AtDensity (biclique s d) P C at h
  have v := repeated_log_at h (U:=U) (J:=J) (fun i hi => by rw [r.2.2,if_pos hi])
    (by omega) (by omega) hp pl
  rw [div_le_iff₀ f,mul_comm (1-P),chargeAt]
  rwa [u,j] at v

theorem rent_price_le (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1/8) (hr : 2 * retained d ≤ η * (η^2 * P)^s) :
    priceAt s d P * rent η d ≤ 1-P+6*η := by
  have B : 0 < 1-P+6*η := by linarith
  by_cases pos : 0 < rent η d
  · obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
    let W := rent η d / (1-P+6*η)
    have cap : AtDensity (biclique s d) P W⁻¹ := by
      intro V _ p R e
      subst P
      apply rect_atomic_at r (by omega) hp (div_pos pos B)
      have t := normalizer_rent (by omega : 1 ≤ U.card) (by omega : 2 ≤ J.card) hp hη h
        (by rwa [u,j])
      rw [j] at t ⊢
      change W * baseAt p R U ≤ _
      unfold W
      rw [div_mul_eq_mul_div,div_le_iff₀ B,mul_comm _ (1-Paths.density p R+6*η)]
      exact t
    have g := optimumAt_le cap hp pl.le
    rw [show W⁻¹ = (1-P+6*η)/rent η d from inv_div _ _,le_div_iff₀ pos] at g
    exact g
  exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (generic_price hs hd hp pl).1)
    (not_lt.mp pos)).trans B.le

theorem uniform_rent (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1/8) (hr : 2 * retained d ≤ η * (η^3)^s) :
    priceAt s d P * retained d ≤ 1-P+6*η + loss d * shift η d := by
  obtain ⟨_,u,_⟩ := generic_price hs hd hp pl
  rcases le_total P η with low|high
  · have g := mul_le_mul_of_nonneg_right u (retained_spec hd).1.le
    rw [loss,inv_mul_cancel₀ (retained_spec hd).1.ne'] at g
    linarith only [g,hη,low,mul_nonneg (zero_le_one.trans (loss_ge hd)) (shift_pos hη hd).le]
  have z : η^3 ≤ η^2 * P := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left high (sq_nonneg _)
  have b := rent_price_le hs hd hp pl hη h
    (hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z _) hη.le))
  unfold rent at b
  linarith only [b,mul_le_mul_of_nonneg_right u (shift_pos hη hd).le]

end FormalResearch.Discrete.Paths.Fan
