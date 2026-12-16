import FormalResearch.Discrete.TightExponent
import FormalResearch.Discrete.ClockEdges
import FormalResearch.Discrete.ClockAverage

/-!
# Uniform positive additive excess

First take the ID alphabet to infinity for a fixed copy count q. Then
take q arbitrarily large to remove the cost of the role partition.
The loss in the lower bound is independent of both r and length.
-/

noncomputable section
set_option synthInstance.maxSize 512
namespace FormalResearch.Discrete.Tight
open Real Finset Filter
open scoped Classical Topology

variable {k r m : ℕ}

theorem finite_clock (J : Type) [Fintype J] [AddCommGroup J]
    (loc : Role k ≃ Fin r) (m q : ℕ) :
    (1 / ((r:ℝ)^r * 9^q)) ^ sidorenko r m ≤
      (clockFactor / 9^(r*(m+2)))^q + (r:ℝ)*(m+2)*(m+2)/Fintype.card J := by
  obtain ⟨p,hp⟩ := tune m
  have hr := role_size loc
  have rr : 2 ≤ r := by omega
  have h : ∀ T : Repeats q k J,
      (1 / ((r:ℝ)^r * 9^q)) ^ sidorenko r m ≤ cycleD r m (graph T) := by
    intro T
    have hg : ∀ S ∈ graph T, S.card = r := by rw [hr]; exact graph_uniform T
    have d : 1 / ((r:ℝ)^r * 9^q) ≤ edgeD r (graph T) := by
      rw [edgeD,← ordered_card hg]
      exact edge_density loc T
    have v : 0 < 1 / ((r:ℝ)^r * 9^q) := by positivity
    exact (Real.rpow_le_rpow v.le d (sidorenko_nonneg _ _)).trans
      (sidorenko_forall hg rr (v.trans_le d) m)
  have e := (trials q k J p).av_le h
  rw [Law.av_const] at e
  exact e.trans (clock_average J hr hp q)

theorem repeated_clock (hr : 3 ≤ r) (m q : ℕ) :
    (1 / ((r:ℝ)^r * 9^q)) ^ sidorenko r m ≤ (clockFactor / 9^(r*(m+2)))^q := by
  let loc : Role (r-3) ≃ Fin r := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega)
  let c := (clockFactor / 9^(r*(m+2)))^q
  let d := (r:ℝ)*(m+2)*(m+2)
  have large : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have l : Tendsto (fun n : ℕ => c + d/((n+1:ℕ):ℝ)) atTop (𝓝 c) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using
      (tendsto_const_nhds (x:=c)).add
        ((tendsto_const_nhds (x:=d)).mul large.inv_tendsto_atTop)
  apply ge_of_tendsto l
  exact Eventually.of_forall fun n => by
    have h := finite_clock (ZMod (n+1)) loc m q
    rw [ZMod.card] at h
    exact h

def clockExcess : ℝ := -log clockFactor / log 9

theorem clockExcess_pos : 0 < clockExcess :=
  div_pos (neg_pos.mpr (Real.log_neg clockFactor_pos clockFactor_lt))
    (Real.log_pos (by norm_num))

theorem sidorenko_lower (hr : 3 ≤ r) (m : ℕ) :
    (r:ℝ)*(m+2) + clockExcess ≤ sidorenko r m := by
  let s := sidorenko r m
  let a := (r:ℝ)*(m+2)*log 9 - log clockFactor - s*log 9
  have bound (q : ℕ) : (q:ℝ)*a ≤ s*r*log r := by
    have e := Real.log_le_log (by positivity) (repeated_clock hr m q)
    rw [Real.log_rpow (by positivity),Real.log_div one_ne_zero (by positivity),
      Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_pow,Real.log_pow,Real.log_div clockFactor_pos.ne' (by positivity),Real.log_pow] at e
    push_cast at e
    unfold a s
    linarith
  have ha : a ≤ 0 := by
    by_contra! h
    obtain ⟨q,hq⟩ := exists_nat_gt (s*r*log r/a)
    exact (bound q).not_gt ((div_lt_iff₀ h).mp hq)
  rw [clockExcess,← le_sub_iff_add_le',div_le_iff₀ (Real.log_pos (by norm_num))]
  unfold a s at ha
  linarith

/-- Two-sided bounds for the supremum in Lee's normalization, including ℓ = 2.
Here ℓ is `m+2`. The excess has positive lower bound independent of r. -/
theorem tight_excess (hr : 3 ≤ r) (m : ℕ) :
    0 < clockExcess ∧ clockExcess ≤ sidorenko r m - (r:ℝ)*(m+2) ∧
    sidorenko r m - (r:ℝ)*(m+2) ≤ (r+3:ℝ)*2^(r-2) - 2*r := by
  refine ⟨clockExcess_pos,by linarith [sidorenko_lower hr m],?_⟩
  have h := sidorenko_upper (r:=r) (by omega) m
  push_cast at h
  linarith

end FormalResearch.Discrete.Tight
