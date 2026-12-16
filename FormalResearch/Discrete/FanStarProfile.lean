import FormalResearch.Discrete.FanProfile

/-!
# The one-center gap via two OR tests

Give the later-only test weight 1−p, the mixed test weight p.
Their common part then equals the tangent profile exactly.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


theorem combined_cover (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    {u : ℝ} (a : 0 < u) (b : u < 1) :
    inversePrice 1 d P ≤ (1-u+(1-P)*u^d)/(1-P*u) + (1-P)*u^d := by
  let w := P*(1-u)/(1-P*u)
  have g : 0 < 1-P*u := sub_pos.mpr ((mul_le_of_le_one_right hp.le b.le).trans_lt pl)
  have w₀ : 0 ≤ w := div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr b.le)) g.le
  have w₁ : w ≤ 1 := (div_le_one g).mpr (by linarith)
  have hw : w*(1-P*u) = P*(1-u) := div_mul_cancel₀ _ g.ne'
  have e : w+(1-w)*(P*u) = P := by linarith only [hw]
  have z := or_floor (by decide : 1 ≤ 1) hd hp pl w₀ w₁
    (mul_nonneg hp.le a.le) (by linarith) e
  rw [pow_one,pow_one,mul_div_cancel_left₀ _ hp.ne'] at z
  have t : inversePrice 1 d P ≤ w/P + (1-w)*u^d + (1-P)*u^d := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne']
    unfold inversePrice
    linarith only [mul_le_mul_of_nonneg_left z.1 (sub_nonneg.mpr pl.le),
      mul_le_mul_of_nonneg_left z.2 hp.le]
  refine t.trans_eq (congrArg (fun r : ℝ => r+(1-P)*u^d) ?_)
  unfold w
  field_simp
  ring

theorem star_profile (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    1-deficit d P ≤ inversePrice 1 d P ∧
    inversePrice 1 d P ≤ 1-deficit d P + deficit d P / ((d:ℝ)-1) := by
  have t := profile_upper (by decide : 1 ≤ 1) hd hp pl
  rw [pow_one] at t
  refine ⟨t,?_⟩
  obtain ⟨a,b,_⟩ := point_spec hd pl
  have h := combined_cover hd hp pl a b
  have z : 0 < 1-P*pointAt d P :=
    sub_pos.mpr ((mul_le_of_le_one_right hp.le b.le).trans_lt pl)
  have dp := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
  have g : deficit d P / ((d:ℝ)-1) = (1-P)*pointAt d P^d := by
    unfold deficit
    rw [mul_assoc,mul_div_cancel_left₀ _ dp.ne']
  rwa [← profile_chord hd pl,mul_div_cancel_right₀ _ z.ne',← g] at h

end FormalResearch.Discrete.Paths.Fan
