import FormalResearch.Discrete.FanMark

/-!
# A scalable finite lower bound

Let the number of ordinary letters grow only after fixing the
pattern, density and permission rate. Every input law remains finite.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {A : Pattern 2 I E} {U J : Finset I} {C p v : ℝ}

/-- A common factor at one prescribed relation density. The sampling
law can depend on the input instance but not on the pin. -/
def AtDensity (A : Pattern 2 I E) (p C : ℝ) :=
  ∀ {V : Type} [Fintype V] (q : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
    Paths.density q R = p → Atomic A q R C

theorem at_density (h : Universal A C) (hp : 0 < p) : AtDensity A p C :=
  fun _ _ e => h _ _ (by rw [e]; exact hp)

theorem at_least_one (h : AtDensity A p C) (hp : 0 < p) (pl : p ≤ 1) : 1 ≤ C := by
  let a := coin p hp.le pl
  let b := coin 0 le_rfl zero_le_one
  have g : Paths.density (sides a b) binary = p := by
    rw [side_density]
    simp [a,b,coin_density]
  exact cap_ge_one (h _ _ g)

theorem finite_mark_at (h : AtDensity A p C) (r : Repeats A U J) (ne : J.Nonempty)
    (hp : 0 < p) (pl : p < 1) (hv : 0 ≤ v) (vl : v ≤ 1) (m : ℕ) [NeZero m] :
    1 ≤ C * ((U.card:ℝ)*(1-v)/(1-p*v) +
      ((U.card:ℝ)^2*shortfall m + (v^U.card)^J.card)/p^U.card) := by
  have b : p*v < 1 := (mul_le_of_le_one_right hp.le vl).trans_lt pl
  have B := sub_pos.mpr b
  let w := p*(1-v)/(1-p*v)
  have w₀ : 0 ≤ w := div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr vl)) B.le
  have w₁ : w ≤ 1 := (div_le_iff₀ B).mpr (by linarith)
  let q := coin w w₀ w₁
  let t := coin (p*v) (by positivity) b.le
  have eq : Paths.density (markPrior m q t) markAllows = p := by
    rw [mark_density]
    change w + (1-w)*(p*v) = p
    unfold w
    field_simp
    ring
  have pe := eq.symm ▸ hp
  have a := split_charge r ne (p:=markPrior m q t) (R:=markAllows) pe (h _ _ eq)
    (pow_nonneg hv U.card) flagged (letterRepeat U) (letter_local _) (by
      intro x hx
      rw [mark_volume q t U x hx,eq]
      change (p*v)^U.card ≤ _
      rw [mul_comm,mul_pow])
  rw [eq] at a
  change 1 ≤ C * ((U.card:ℝ)*(marked m q).mass flagged / p +
    ((iid I (marked m q)).mass (letterRepeat U) + (v^U.card)^J.card)/p^U.card) at a
  rw [marked_flag,show q.p true = w from rfl,show (U.card:ℝ)*w / p =
    U.card*(1-v)/(1-p*v) by unfold w; field_simp] at a
  exact a.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_right (add_le_add_left (letter_cost m q U) _)
      (by positivity)) _) (zero_le_one.trans (at_least_one h hp pl.le)))

theorem finite_mark (h : Universal A C) (r : Repeats A U J) (ne : J.Nonempty)
    (hp : 0 < p) (pl : p < 1) (hv : 0 ≤ v) (vl : v ≤ 1) (m : ℕ) [NeZero m] :
    1 ≤ C * ((U.card:ℝ)*(1-v)/(1-p*v) +
      ((U.card:ℝ)^2*shortfall m + (v^U.card)^J.card)/p^U.card) :=
  finite_mark_at (at_density h hp) r ne hp pl hv vl m

theorem repeated_mark_at (h : AtDensity A p C) (r : Repeats A U J) (ne : J.Nonempty)
    (hp : 0 < p) (pl : p < 1) (hv : 0 ≤ v) (vl : v ≤ 1) :
    1 ≤ C * ((U.card:ℝ)*(1-v)/(1-p*v) + v^(U.card*J.card)/p^U.card) := by
  have a : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have b : Tendsto shortfall atTop (𝓝 0) := by
    have e := (a.const_mul_atTop (by norm_num : (0:ℝ) < 2)).inv_tendsto_atTop
    change Tendsto (fun n : ℕ => 1/(2*(n:ℝ))) atTop (𝓝 0)
    simp only [one_div]
    exact e
  have t := (((b.const_mul ((U.card:ℝ)^2)).add_const ((v^U.card)^J.card)).div_const (p^U.card)
    |>.const_add ((U.card:ℝ)*(1-v)/(1-p*v))).const_mul C
  simp only [mul_zero,zero_add,← pow_mul] at t
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop 1] with m hm
  let : NeZero m := ⟨by omega⟩
  rw [pow_mul]
  exact finite_mark_at h r ne hp pl hv vl m

theorem repeated_mark (h : Universal A C) (r : Repeats A U J) (ne : J.Nonempty)
    (hp : 0 < p) (pl : p < 1) (hv : 0 ≤ v) (vl : v ≤ 1) :
    1 ≤ C * ((U.card:ℝ)*(1-v)/(1-p*v) + v^(U.card*J.card)/p^U.card) :=
  repeated_mark_at (at_density h hp) r ne hp pl hv vl

end FormalResearch.Discrete.Paths.Fan
