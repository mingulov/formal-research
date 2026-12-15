import FormalResearch.Discrete.FanDebit

/-!
# One missing slot

An unusually large common-neighborhood score forces all the
leave-one-out conditional loads to be large at the same time.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem response (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I)
    (x : I → V) (i : I) (y : V) (h : common R U x y) :
    column p R y ≤ (iid I (p 1)).mass (fun z => common R U (splice {i} x z) y) := by
  have g := common_slice p R ({i} : Finset I) y
  rw [card_singleton,pow_one] at g
  rw [← g]
  apply Law.mass_le
  intro z a j hj
  by_cases e : j = i
  · simpa [e,splice] using a i (mem_singleton_self i)
  simpa [splice,e] using h j hj

theorem response_mean (hs : 2 ≤ U.card) (hp : 0 < Paths.density p R)
    (hη : 0 < η) (x : I → V) (i : I) :
    η * Paths.density p R * (1-η) * volume p R U x ≤
      η * refresh (p 1) {i} (volume p R U) x + (baseAt p R U-1) := by
  let a := η * Paths.density p R * (1-η)
  let f (z : I → V) (y : V) := common R U (splice {i} x z) y
  change a * (p 0).mass (common R U x) ≤
    η * (iid I (p 1)).av (fun z => (p 0).mass (f z)) + _
  rw [mass_flip _ _ f,← debit_mean hp U,Law.mass,← Law.av_scale,← Law.av_scale,← Law.av_add]
  apply Law.av_le
  intro y
  by_cases e : common R U x y
  · rw [if_pos e,mul_one]
    exact (debit_compensates hs hp (Law.mass_one _ _) (Law.mass_nonneg _ _)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (response p R U x i y e) hη.le) _)
  rw [if_neg e,mul_zero]
  exact add_nonneg (mul_nonneg hη.le (Law.mass_nonneg _ _)) ((sq_nonneg _).trans
    (debit_quad hs (div_nonneg (Law.mass_nonneg _ _) hp.le)))

theorem response_shift (hs : 2 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R)
    (hη : 0 < η) (x : I → V) (i : I) :
    η * Paths.density p R * (1-η) * ratioAt p R U x ≤
      η * (refresh (p 1) {i} (loadAt d p R U) x + 1) +
        normal d p R U / Paths.density p R ^ U.card := by
  have b : refresh (p 1) {i} (ratioAt p R U) x ≤
      refresh (p 1) {i} (loadAt d p R U) x + 1 := by
    unfold refresh
    rw [← (iid I (p 1)).av_const 1,← Law.av_add]
    apply Law.av_le
    intro z
    apply sub_le_iff_le_add.mp
    exact (le_add_of_nonneg_right (retained_spec hd).1.le).trans (clip_floor hd (ratio_nonneg _ _ _ _))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b hη.le)
    (div_le_div_of_nonneg_right (base_le hd p R U) (pow_nonneg hp.le _)))
  have g := div_le_div_of_nonneg_right (response_mean hs hp hη x i) (pow_nonneg hp.le U.card)
  rw [add_div] at g
  simp only [refresh,ratioAt,Law.av,← mul_div_assoc,← sum_div] at g ⊢
  exact g

theorem shift_sees (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U : Finset I) (d : ℕ) (i : I) :
    Sees (U.erase i) (refresh (p 1) {i} (loadAt d p R U)) := by
  intro x y g
  apply Law.av_congr
  intro z _
  apply congrArg (clip d)
  apply ratio_sees p R U
  intro j hj
  by_cases h : j = i
  · simp [splice,h]
  simp [splice,h,g j (mem_erase.mpr ⟨h,hj⟩)]

end FormalResearch.Discrete.Paths.Fan
