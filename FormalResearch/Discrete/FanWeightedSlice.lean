import FormalResearch.Discrete.FanInterpolation

/-!
# Charging free earlier letters

Before either normalization, condition on one later symbol. A full
pin of the earlier side means zero free letters; no positivity of
individual letter probabilities is required.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I)

def available (w : V → ℝ) (x : I → V) (y : V) :=
  if common R U x y then w y / Paths.density p R ^ U.card else 0

def score (w : V → ℝ) (x : I → V) := (p 0).av (available p R U w x)

omit [Fintype I] [DecidableEq I] in
theorem available_nn {w : V → ℝ} (h : ∀ y, 0 ≤ w y) (x : I → V) (y : V) :
    0 ≤ available p R U w x y := by
  unfold available
  split
  · exact div_nonneg (h y) (pow_nonneg (Law.mass_nonneg _ _) _)
  · exact le_rfl

omit [Fintype I] [DecidableEq I] in
theorem score_nn {w : V → ℝ} (h : ∀ y, 0 ≤ w y) (x : I → V) : 0 ≤ score p R U w x :=
  av_nn _ (available_nn p R U h x)

theorem score_mean : (iid I (p 1)).av (score p R U (front p R U.card)) =
    anchored p R U.card U.card := by
  unfold score anchored
  rw [Law.av_comm _ _ (available p R U _)]
  apply Law.av_congr
  intro y _
  let a := front p R U.card y / Paths.density p R ^ U.card
  have eq (x : I → V) : available p R U (front p R U.card) x y =
      a * (if common R U x y then 1 else 0) := by
    by_cases h : common R U x y <;> simp [h,available,a]
  simp_rw [eq]
  rw [Law.av_scale]
  change a * (iid I (p 1)).mass (fun x => common R U x y) = _
  rw [common_slice,normalized,div_pow]
  unfold a
  ring

theorem earlier_slice (S : Finset I) (a : I → V) (y : V) :
    (iid I (p 1)).mass (fun x => common R U x y ∧ onSet S a x) ≤
      (column p R y)^(U \ S).card * (iid I (p 1)).mass (onSet S a) := by
  rw [← common_slice p R (U \ S) y]
  refine le_trans (Law.mass_le _ (B:=fun x => common R (U \ S) x y ∧ onSet S a x)
    (fun x h => ⟨fun i hi => h.1 i (mem_sdiff.mp hi).1,h.2⟩)) (le_of_eq ?_)
  exact independent_events (fun _ : I => p 1) S (fun x => common R (U \ S) x y) (onSet S a)
    (fun x z => by
      have g (i) (hi : i ∈ U \ S) : splice S x z i = x i := by simp [splice,(mem_sdiff.mp hi).2]
      exact ⟨fun h i hi => (g i hi) ▸ h i hi,fun h i hi => (g i hi).symm ▸ h i hi⟩)
    (fun x z => by simp +contextual [onSet,splice])

variable {p R}

theorem sliced_score (hp : 0 < Paths.density p R) (S : Finset I) (a : I → V) :
    Paths.density p R ^ (S ∩ U).card * (iid I (p 1)).av
      (fun x => if onSet S a x then score p R U (front p R U.card) x else 0) ≤
      anchored p R U.card (U \ S).card * (iid I (p 1)).mass (onSet S a) := by
  let L := iid I (p 1)
  let A (x : I → V) (y : V) := common R U x y ∧ onSet S a x
  let B (y : V) := Paths.density p R ^ (S ∩ U).card * (front p R U.card y / Paths.density p R ^ U.card)
  let f (x : I → V) (y : V) := B y * (if A x y then 1 else 0)
  have e (x : I → V) : Paths.density p R ^ (S ∩ U).card *
      (if onSet S a x then score p R U (front p R U.card) x else 0) = (p 0).av (f x) := by
    by_cases h : onSet S a x
    · rw [if_pos h,score,← Law.av_scale]
      apply Law.av_congr
      intro y _
      by_cases u : common R U x y <;> simp [f,B,A,h,u,available]
    · simp [f,A,h,Law.av_const]
  rw [← Law.av_scale]
  simp_rw [e]
  rw [Law.av_comm _ _ f,anchored,mul_comm _ (L.mass _),← Law.av_scale]
  apply Law.av_le
  intro y
  unfold f
  rw [Law.av_scale]
  have z : 0 ≤ B y := mul_nonneg (pow_nonneg hp.le _)
    (div_nonneg (modest_spec U.card hp _).1.le (pow_nonneg hp.le _))
  have mv : L.av (fun x => if A x y then 1 else 0) = L.mass (fun x => A x y) := by
    apply L.av_congr
    intro x _
    by_cases h : A x y <;> simp only [h,↓reduceIte]
  rw [mv]
  refine le_trans (mul_le_mul_of_nonneg_left (earlier_slice p R U S a y) z) (le_of_eq ?_)
  have pwr : Paths.density p R ^ U.card =
      Paths.density p R ^ (U \ S).card * Paths.density p R ^ (S ∩ U).card := by
    rw [← pow_add,inter_comm,card_sdiff_add_card_inter]
  rw [normalized,div_pow]
  unfold B
  rw [pwr]
  field_simp
  rfl

end FormalResearch.Discrete.Paths.Fan
