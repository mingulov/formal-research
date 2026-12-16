import FormalResearch.Discrete.FanRectangle

/-!
# Clipping a common neighborhood at the nominal density

The actual average codegree may exceed the nominal power. The
surplus must be retained to pay for partial pins of the earlier side.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}

def loadAt (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) (x : I → V) :=
  clip d (volume p R U x / Paths.density p R ^ U.card)

omit [Fintype I] [DecidableEq I] in
theorem loadAt_nn (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) (x : I → V) :
    0 ≤ loadAt d p R U x := clip_nn
      (div_nonneg (volume_nn _ _ _ _) (pow_nonneg (Law.mass_nonneg _ _) _))

def normal (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :=
  (iid I (p 1)).av (loadAt d p R U)

def leftLaw (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :=
  tilt (iid I (p 1)) (loadAt d p R U) (loadAt_nn _ _ _ _)

theorem load_level (h : 2 ≤ d) (hp : 0 < Paths.density p R) (U : Finset I) :
    retained d * (level p R U / Paths.density p R ^ U.card) ≤ normal d p R U := by
  let g (x : I → V) := volume p R U x / Paths.density p R ^ U.card
  have one : (iid I (p 1)).av g = level p R U / Paths.density p R ^ U.card := by
    unfold Law.av g level
    simp only [← mul_div_assoc,← sum_div,Law.av]
  have z := (iid I (p 1)).av_le (g:=loadAt d p R U)
    (f:=fun x => g x-1+retained d)
    (fun x => clip_floor h (div_nonneg (volume_nn _ _ _ _) (pow_nonneg hp.le _)))
  rw [Law.av_add,Law.av_sub,one,Law.av_const,Law.av_const] at z
  have w := (one_le_div (pow_pos hp U.card)).mpr (level_ge p R U)
  refine le_trans ?_ z
  nlinarith only [mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr (retained_spec h).2)]

theorem normal_lower (h : 2 ≤ d) (hp : 0 < Paths.density p R) (U : Finset I) :
    retained d ≤ normal d p R U := by
  have w := (one_le_div (pow_pos hp U.card)).mpr (level_ge p R U)
  exact (le_mul_of_one_le_right (retained_spec h).1.le w).trans (load_level h hp U)

theorem normal_pos (h : 2 ≤ d) (hp : 0 < Paths.density p R) (U : Finset I) :
    0 < normal d p R U := (retained_spec h).1.trans_le (normal_lower h hp U)

theorem leftLaw_atom (h : 2 ≤ d) (hp : 0 < Paths.density p R) (U : Finset I) (x : I → V) :
    normal d p R U * (leftLaw d p R U).p x = (iid I (p 1)).p x * loadAt d p R U x := by
  have a := normal_pos h hp U
  unfold leftLaw tilt
  unfold normal at *
  rw [dif_pos a]
  exact mul_div_cancel₀ _ a.ne'

theorem volume_pos (h : 2 ≤ d) (hp : 0 < Paths.density p R) {U : Finset I} {x : I → V}
    (a : 0 < (leftLaw d p R U).p x) : 0 < volume p R U x := by
  have b := ((tilt_pos (hq:=loadAt_nn d p R U) (normal_pos h hp U) x).mp a).2
  exact (div_pos_iff_of_pos_right (pow_pos hp U.card)).mp (b.trans_le (min_le_left _ _))

end FormalResearch.Discrete.Paths.Fan
