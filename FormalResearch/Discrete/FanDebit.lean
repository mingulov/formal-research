import FormalResearch.Discrete.FanLoomis

/-!
# Paying for nonregular columns

The excess s-th normalized moment controls dropping any one
condition, even with no positive lower bound on column degrees.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def ratioAt (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) (x : I → V) :=
  volume p R U x / Paths.density p R ^ U.card

def baseAt (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :=
  level p R U / Paths.density p R ^ U.card

def debit (s : ℕ) (x : ℝ) := x^s-1-s*(x-1)

omit [DecidableEq I] [Fintype I] in
theorem ratio_nonneg (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I)
    (x : I → V) : 0 ≤ ratioAt p R U x :=
  div_nonneg (volume_nn _ _ _ _) (pow_nonneg (Law.mass_nonneg _ _) _)

omit [DecidableEq I] [Fintype I] in
theorem ratio_sees (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :
    Sees U (ratioAt p R U) := by
  intro x y g
  have e : common R U x = common R U y := by
    funext z
    exact propext ⟨fun h i hi => g i hi ▸ h i hi,fun h i hi => (g i hi).symm ▸ h i hi⟩
  rw [ratioAt,ratioAt,volume,volume,e]

theorem ratio_mean (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :
    (iid I (p 1)).av (ratioAt p R U) = baseAt p R U := by
  simp only [ratioAt,baseAt,level,Law.av,← mul_div_assoc,← sum_div]

theorem base_ge (hp : 0 < Paths.density p R) (U : Finset I) :
    1 ≤ baseAt p R U := (one_le_div (pow_pos hp _)).mpr (level_ge p R U)

theorem base_le (hd : 2 ≤ d) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :
    baseAt p R U - 1 ≤ normal d p R U := by
  have g : (iid I (p 1)).av (fun x => ratioAt p R U x-1) ≤ normal d p R U :=
    Law.av_le _ fun x => (le_add_of_nonneg_right (retained_spec hd).1.le).trans
      (clip_floor hd (ratio_nonneg _ _ _ _))
  rwa [Law.av_sub,ratio_mean,Law.av_const] at g

theorem debit_quad (hs : 2 ≤ s) (hx : 0 ≤ x) : (x-1)^2 ≤ debit s x := by
  have h := power_mix hx hs
  have a : (2:ℝ) ≤ s := by exact_mod_cast hs
  norm_num only [Nat.cast_ofNat] at h
  unfold debit
  linarith only [h,mul_le_mul_of_nonneg_right a (sq_nonneg (x-1))]

theorem debit_mean (hp : 0 < Paths.density p R) (U : Finset I) :
    (p 0).av (fun y => debit U.card (normalized p R y)) = baseAt p R U-1 := by
  have g : (p 0).av (normalized p R) = 1 := by
    unfold normalized Law.av
    rw [← div_self hp.ne',← column_mean p R]
    simp only [← mul_div_assoc,← sum_div,Law.av]
  have z : (p 0).av (fun y => normalized p R y ^ U.card) = baseAt p R U := by
    simp only [baseAt,level_eq,moment,normalized,Law.av,div_pow,← mul_div_assoc,← sum_div]
  unfold debit
  rw [Law.av_sub,Law.av_scale,Law.av_sub,Law.av_sub,z,g,Law.av_const]
  ring

theorem debit_compensates (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1) (hx : 0 ≤ x) :
    η * P * (1-η) ≤ η * x + debit s (x/P) := by
  have g : η*(1-η) ≤ η*(x/P) + (x/P-1)^2 := by
    linarith only [sq_nonneg (2*(x/P-1)+η),sq_nonneg η]
  have e := mul_le_mul_of_nonneg_left g hp.le
  rw [mul_add,mul_left_comm P η (x/P),mul_div_cancel₀ _ hp.ne'] at e
  linarith only [e,mul_le_of_le_one_left (sq_nonneg (x/P-1)) pl,
    debit_quad hs (div_nonneg hx hp.le)]

end FormalResearch.Discrete.Paths.Fan
