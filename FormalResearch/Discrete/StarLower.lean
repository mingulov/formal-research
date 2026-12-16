import FormalResearch.Discrete.StarAverage

/-!
# The excess is at least linear in the uniformity

The limit in the ID alphabet is taken at fixed copy count. Only then
do we let the number of phase pairs tend to infinity.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset Filter
open scoped Classical Topology

variable {k r d e l m q : ℕ} {J : Type}

theorem repeated_clock (hr : 3 ≤ r) (m q : ℕ) :
    (1 / ((r:ℝ)^r * 9^q)) ^ sidorenko r m ≤ (clockFactor^((r-1)/2) / 9^(r*(m+2)))^q := by
  let loc : Role (r-3) ≃ Fin r := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega)
  let f : Frame (r-3) ((r-1)/2) ((r-1)%2) := frame (by omega)
  let c := (clockFactor^((r-1)/2) / 9^(r*(m+2)))^q
  let d := (r:ℝ)*(m+2)*(m+2)
  have large : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have l : Tendsto (fun n : ℕ => c + d/((n+1:ℕ):ℝ)) atTop (𝓝 c) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using
      (tendsto_const_nhds (x:=c)).add
        ((tendsto_const_nhds (x:=d)).mul large.inv_tendsto_atTop)
  apply ge_of_tendsto l
  exact Eventually.of_forall fun n => by
    have h := finite_clock f (ZMod (n+1)) loc m q
    rw [ZMod.card] at h
    exact h

theorem sidorenko_lower (hr : 3 ≤ r) (m : ℕ) :
    (r:ℝ)*(m+2) + (((r-1)/2:ℕ):ℝ)*clockExcess ≤ sidorenko r m := by
  let s := sidorenko r m
  let a := (r:ℝ)*(m+2)*log 9 - (((r-1)/2:ℕ):ℝ)*log clockFactor - s*log 9
  have bound (q : ℕ) : (q:ℝ)*a ≤ s*r*log r := by
    have e := Real.log_le_log (by positivity) (repeated_clock hr m q)
    rw [Real.log_rpow (by positivity),Real.log_div one_ne_zero (by positivity),
      Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_pow,Real.log_pow,Real.log_div (pow_ne_zero _ clockFactor_pos.ne') (by positivity),
      Real.log_pow,Real.log_pow] at e
    push_cast at e
    unfold a s
    linarith
  have ha : a ≤ 0 := by
    by_contra! h
    obtain ⟨q,hq⟩ := exists_nat_gt (s*r*log r/a)
    exact (bound q).not_gt ((div_lt_iff₀ h).mp hq)
  rw [clockExcess,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (Real.log_pos (by norm_num))]
  unfold a s at ha
  linarith

theorem tight_excess (hr : 3 ≤ r) (m : ℕ) :
    0 < clockExcess ∧ (((r-1)/2:ℕ):ℝ)*clockExcess ≤ sidorenko r m - (r:ℝ)*(m+2) ∧
    sidorenko r m - (r:ℝ)*(m+2) ≤ (r+3:ℝ)*2^(r-2) - 2*r := by
  exact ⟨clockExcess_pos,by linarith [sidorenko_lower hr m],
    (FormalResearch.Discrete.Tight.tight_excess hr m).2.2⟩

end FormalResearch.Discrete.Tight.Star
