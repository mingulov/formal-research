import FormalResearch.Discrete.FanBandWeight

/-!
# Simultaneous caps on one rectangle away from its natural scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}

theorem band_near_log (h : 1/2 ≤ P) (pl : P < 1) :
    -log P ≤ 2*(1-P) := by
  have hp : 0 < P := by linarith
  refine le_trans (b:=P⁻¹-1) (by linarith only [one_sub_inv_le_log_of_pos hp]) ?_
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,mul_inv_cancel₀ hp.ne']
  nlinarith

theorem band_near (r : Rectangle A U J) (hd : 2 ≤ J.card) (bd : J.card ≤ D)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    Atomic A p R (exp (2*D*(U.card*(1-P)))) := by
  have d : (J.card:ℝ) ≤ D := by exact_mod_cast bd
  have u : (1:ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr r.1
  have n : 0 < Paths.density p R := by rwa [e]
  rcases le_total (1/2 : ℝ) P with h|h
  · have t := power_line hd (pow_pos hp U.card) (pow_le_one₀ hp.le pl.le)
    refine enlarge (rect_atomic_at r hd n (pow_pos (pow_pos hp U.card) (J.card-1))
      (clip_average (L:=(P^U.card)^(J.card-1)*J.card) n (by rw [e]; exact t))) ?_
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_inv,log_pow,log_pow]
    have a : ((J.card-1:ℕ):ℝ) ≤ D := by exact_mod_cast (by omega : J.card-1 ≤ D)
    have g := mul_le_mul a (band_near_log h pl) (neg_nonneg.mpr (Real.log_neg hp pl).le)
      (Nat.cast_nonneg D)
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg U.card)]
  refine enlarge (rect_upper r hd p R n) ?_
  have l : loss J.card ≤ J.card := by
    rw [loss,inv_le_iff_one_le_mul₀ (retained_spec hd).1,retained]
    have v : (1:ℝ) ≤ J.card := by exact_mod_cast (by omega : 1 ≤ J.card)
    have t := (corner_spec hd).2.1
    nlinarith only [corner_mass hd,mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr t.le)]
  have x : 1 ≤ 2*((U.card:ℝ)*(1-P)) := by nlinarith
  linarith only [add_one_le_exp (2*D*(U.card*(1-P))),l,d,
    mul_le_mul_of_nonneg_left x (Nat.cast_nonneg D)]

theorem band_far (hs : 2 ≤ s) (hd : 2 ≤ d) (bd : d ≤ D)
    (hp : 0 < P) (pl : P < 1) :
    capAt s d P ≤ exp (2*D*((s:ℝ)*(1-P))⁻¹) := by
  have a : (2:ℝ) ≤ d := by exact_mod_cast hd
  have b : (d:ℝ) ≤ D := by exact_mod_cast bd
  have v := Real.log_nonneg (show 1 ≤ (d:ℝ)-1 by linarith)
  let t := gapAt s d P
  have t₀ : 0 < t := (gap_spec hs hd hp).1
  have t₁ : t < 1 := gap_small hs hd hp pl
  have den := sub_pos.mpr t₁
  have eq : capAt s d P - 1 = t/(1-t) := by
    change (1-t)⁻¹ - 1 = _
    field_simp
    ring
  have f : (s:ℝ)*(1-P) ≤ -((d:ℝ)-1)*log t :=
    by
      refine le_trans ?_ (gap_log hs hd hp)
      linarith only [v,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (Nat.cast_nonneg s)]
  have z := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos t₀) t₀.le
  rw [mul_sub,mul_inv_cancel₀ t₀.ne'] at z
  have x : 0 < (s:ℝ)*(1-P) := mul_pos (by positivity) (sub_pos.mpr pl)
  have g : capAt s d P-1 ≤ 2*D*((s:ℝ)*(1-P))⁻¹ := by
    rw [eq,← div_eq_mul_inv,le_div_iff₀ x,div_mul_eq_mul_div,div_le_iff₀ den]
    linarith only [mul_le_mul_of_nonneg_left f t₀.le,
      mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ (d:ℝ)-1),
      mul_le_mul_of_nonneg_right (by linarith : (d:ℝ)-1 ≤ 2*D) den.le]
  linarith only [g,add_one_le_exp (2*D*((s:ℝ)*(1-P))⁻¹)]

def bandCost (D : ℕ) (x : ℝ) := exp (2*D*min x x⁻¹)

theorem band_rectangle (r : Rectangle A U J) (hd : 2 ≤ J.card) (bd : J.card ≤ D)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    Atomic A p R (bandCost D (U.card*(1-P))) := by
  let x := U.card*(1-P)
  have s := card_pos.mpr r.1
  have n : 0 < x := mul_pos (by positivity) (sub_pos.mpr pl)
  change Atomic A p R (exp (2*D*min x x⁻¹))
  rcases le_total x 1 with h|h
  · rw [min_eq_left (h.trans ((one_le_inv₀ n).mpr h))]
    exact band_near r hd bd hp pl e
  rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h)]
  have t : 2 ≤ U.card := by
    by_contra! k
    have w : U.card = 1 := by omega
    unfold x at h
    rw [w,Nat.cast_one,one_mul] at h
    linarith
  exact enlarge (density_upper r t hd hp pl p R e) (band_far t hd bd hp pl)

end FormalResearch.Discrete.Paths.Fan
