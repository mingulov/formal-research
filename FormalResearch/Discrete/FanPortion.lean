import FormalResearch.Discrete.FanSpike

/-!
# A tangent on the relative scale

The relevant logarithm is log of the expected number of missing
tips per center, not log of the total number of tips.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def scaleLoss (d : ℕ) (P : ℝ) := d*(1-P)

def portion (d : ℕ) (P η : ℝ) :=
  log (η * scaleLoss d P) / ((d:ℝ)-1+log (η * scaleLoss d P))

theorem portion_bounds (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1) (g : 1 < η * scaleLoss d P) :
    0 < portion d P η ∧ portion d P η ≤ η*(1-P) ∧ portion d P η ≤ 1 := by
  let L := log (η * scaleLoss d P)
  have l : 0 < L := log_pos g
  have t := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
  have p := sub_pos.mpr pl
  have z : η*(1-P) ≤ 1 := mul_le_one₀ h p.le (by linarith)
  have u : portion d P η ≤ η*(1-P) := by
    change L/((d:ℝ)-1+L) ≤ _
    rw [div_le_iff₀ (by positivity)]
    have w : L ≤ η * scaleLoss d P -1 := log_le_sub_one_of_pos (zero_lt_one.trans g)
    unfold scaleLoss at w
    linarith only [w,z,mul_nonneg (mul_nonneg hη.le p.le) l.le]
  exact ⟨div_pos l (add_pos t l),u,u.trans z⟩

theorem portion_curve (hd : 2 ≤ d) (pl : P < 1) (hη : 0 < η)
    (g : 1 < η * scaleLoss d P) (hx : 0 ≤ x) :
    x-1+portion d P η ≤ η*(1-P)*x^d := by
  let B := η * scaleLoss d P
  let u := B⁻¹ ^ (((d-1:ℕ):ℝ)⁻¹)
  have b : 0 < B := zero_lt_one.trans g
  have up : 0 < u := by unfold u; positivity
  have f : u^(d-1) = B⁻¹ := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have a : η*(1-P)*((d:ℝ)*u^(d-1))=1 := by
    rw [f,← mul_assoc,show η*(1-P)*(d:ℝ)=B by unfold B scaleLoss; ring,
      mul_inv_cancel₀ b.ne']
  have t := tangent up.le hx d
  have w := mul_le_mul_of_nonneg_left t (mul_nonneg hη.le (sub_nonneg.mpr pl.le))
  rw [← mul_assoc,a,one_mul] at w
  have e := congrArg log f
  rw [log_inv,log_pow,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at e
  have q := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos up) up.le
  rw [mul_sub,mul_inv_cancel₀ up.ne'] at q
  have dp := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
  have l : 0 < log B := log_pos g
  have r : portion d P η ≤ 1-u := by
    change log B / ((d:ℝ)-1+log B) ≤ _
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left q dp.le,congrArg (fun y : ℝ => y*u) e]
  linarith only [w,r,mul_nonneg (mul_nonneg hη.le (sub_nonneg.mpr pl.le)) (pow_nonneg up.le d)]

theorem spike_clip (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1) (g : 1 < η * scaleLoss d P)
    (hx : 0 ≤ x) (q : x-1 ≤ s*stepAt s P) :
    x-1+portion d P η ≤ (1+2*η)*stepAt s P*clip d x +
      s*stepAt s P*spike η (stepAt s P) x := by
  have a := step_pos s hp pl
  have l := mul_le_mul_of_nonneg_left (step_ge s hp pl) hη.le
  have v := (portion_bounds hd hp pl hη h g).2.1.trans l
  have n : 0 ≤ spike η (stepAt s P) x := by unfold spike; split <;> norm_num
  have m : 0 ≤ s*stepAt s P*spike η (stepAt s P) x := by positivity
  rcases le_total x 1 with f|f
  · have z := pow_le_pow_of_le_one hx f (by omega : 1 ≤ d)
    rw [pow_one] at z
    rw [clip,min_eq_right z]
    have b : η*(1-P) ≤ (1+2*η)*stepAt s P := l.trans
      (mul_le_mul_of_nonneg_right (by linarith) a.le)
    exact (portion_curve hd pl hη g hx).trans ((mul_le_mul_of_nonneg_right b
      (pow_nonneg hx d)).trans (le_add_of_nonneg_right m))
  have z := pow_le_pow_right₀ f (by omega : 1 ≤ d)
  rw [pow_one] at z
  rw [clip,min_eq_left z]
  have r := le_mul_of_one_le_right (show 0 ≤ (1+2*η)*stepAt s P by positivity) f
  unfold spike
  split
  · linarith only [v,q,r,a,mul_nonneg hη.le a.le]
  · rename_i e
    linarith only [v,e,r]

end FormalResearch.Discrete.Paths.Fan
