import FormalResearch.Discrete.FanRectTilt

/-!
# Pins on a subset of the earlier side

Delete the pinned constraints inside the common neighborhood,
use independence, then pay the deleted powers with moment ratios.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}

theorem slice_level (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U s : Finset I) (a : I → V) :
    (iid I (p 1)).av (fun x => if onSet s a x then volume p R U x else 0) ≤
      level p R (U \ s) * (iid I (p 1)).mass (onSet s a) := by
  let G (x : I → V) (y : V) := common R U x y ∧ onSet s a x
  have e (x : I → V) : (if onSet s a x then volume p R U x else 0) = (p 0).mass (G x) := by
    by_cases h : onSet s a x <;> simp [h,G,volume,Law.mass,Law.av_const]
  simp_rw [e]
  rw [mass_flip _ _ G]
  unfold level volume
  rw [mass_flip _ _ (common R _)]
  rw [mul_comm _ ((iid I (p 1)).mass _),← Law.av_scale]
  apply Law.av_le
  intro y
  unfold iid
  rw [mul_comm,← independent_events (fun _ : I => p 1) s _ _ ?_ ?_]
  · exact Law.mass_le _ fun x h => ⟨fun i hi => h.1 i (mem_sdiff.mp hi).1,h.2⟩
  · intro x z
    have g (i) (hi : i ∈ U \ s) : splice s x z i = x i := by simp [splice,(mem_sdiff.mp hi).2]
    exact ⟨fun h i hi => (g i hi) ▸ h i hi,fun h i hi => (g i hi).symm ▸ h i hi⟩
  · intro x z
    simp +contextual [onSet,splice]

theorem slice_scale (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U s : Finset I) :
    Paths.density p R ^ (s ∩ U).card * level p R (U \ s) ≤ level p R U := by
  rw [level_eq,level_eq,← column_mean,inter_comm]
  exact (moment_gap (p 0) (q:=column p R) (fun _ => Law.mass_nonneg _ _) _ _).trans_eq
    (by rw [card_sdiff_add_card_inter])

theorem leftLaw_charge (h : 2 ≤ d) (hp : 0 < Paths.density p R)
    (U s : Finset I) (a : I → V) :
    (Paths.density p R ^ U.card * normal d p R U) *
      (leftLaw d p R U).mass (onSet s a) ≤
      level p R (U \ s) * (iid I (p 1)).mass (onSet s a) := by
  refine le_trans ?_ (slice_level p R U s a)
  rw [Law.mass,Law.av,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases b : onSet s a x
  · simp only [b,↓reduceIte,mul_one]
    rw [mul_assoc,leftLaw_atom h hp,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Law.nn _ _)
    rw [← le_div_iff₀' (pow_pos hp _)]
    exact min_le_left _ _
  · simp [b]

theorem leftLaw_cap_at {W : ℝ} (h : 2 ≤ d) (hp : 0 < Paths.density p R)
    (U s : Finset I) (a : I → V)
    (floor : W * (level p R U / Paths.density p R ^ U.card) ≤ normal d p R U) :
    W * (Paths.density p R ^ (s ∩ U).card * (leftLaw d p R U).mass (onSet s a)) ≤
      (iid I (p 1)).mass (onSet s a) := by
  have b := floor
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos hp _),mul_comm (normal d p R U)] at b
  have m := (mul_le_mul_of_nonneg_right b ((leftLaw d p R U).mass_nonneg (onSet s a))).trans
    (leftLaw_charge h hp U s a)
  have f := mul_le_mul_of_nonneg_left m (pow_nonneg hp.le (s ∩ U).card)
  have j := mul_le_mul_of_nonneg_right (slice_scale p R U s) ((iid I (p 1)).mass_nonneg (onSet s a))
  have pos := (pow_pos hp U.card).trans_le (level_ge p R U)
  apply le_of_mul_le_mul_left _ pos
  linarith only [f,j]

theorem leftLaw_cap (h : 2 ≤ d) (hp : 0 < Paths.density p R)
    (U s : Finset I) (a : I → V) :
    retained d * (Paths.density p R ^ (s ∩ U).card * (leftLaw d p R U).mass (onSet s a)) ≤
      (iid I (p 1)).mass (onSet s a) :=
  leftLaw_cap_at h hp U s a (load_level h hp U)

end FormalResearch.Discrete.Paths.Fan
