import FormalResearch.Discrete.FanSubset

/-!
# A general obstruction for repeated rows

Split satisfying tuples into two events. Earlier assignments in
an exceptional set pay once. Outside the set, each copy has common
neighborhood mass at most a strict fraction of the nominal power.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E} {U J : Finset I}

def Repeats (A : Pattern 2 I E) (U J : Finset I) := ∀ j ∈ J, parents A j = U

omit [DecidableEq I] in
theorem repeat_left (r : Repeats A U J) (ne : J.Nonempty) :
    (∑ i ∈ U, paths A 1 i) = U.card := by
  obtain ⟨j,hj⟩ := ne
  have g : ∀ i ∈ U, paths A 1 i = 1 := fun i hi => active_price
    (show i ∈ parents A j by rwa [r j hj])
  rw [sum_congr rfl g]
  simp

omit [DecidableEq I] in
theorem repeat_right (r : Repeats A U J) :
    (∑ i ∈ J, paths A 0 i) = U.card * J.card := by
  rw [sum_congr rfl (fun j hj => (later_price A j).trans (congrArg card (r j hj)))]
  simp [Nat.mul_comm]

def repeated (R : (Fin 2 → V) → Prop) (U J : Finset I) (z : Assignment 2 I V) :=
  ∀ j ∈ J, common R U (z 1) (z 0 j)

omit [Fintype V] [DecidableEq I] in
theorem repeated_valid (r : Repeats A U J) (R : (Fin 2 → V) → Prop)
    (z : Assignment 2 I V) (hz : fits A R z) : repeated R U J z := by
  rw [← scan_parents] at hz
  exact fun j hj i hi => hz i j (by rwa [r j hj])

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem repeated_local (R : (Fin 2 → V) → Prop) (U J : Finset I)
    (z x : Assignment 2 I V) (h : pin (sides U J) z x) :
    repeated R U J x ↔ repeated R U J z := by
  have e (i j) (hi : i ∈ U) (hj : j ∈ J) :
      hit R (x 0 j) (x 1 i) ↔ hit R (z 0 j) (z 1 i) := by
    rw [h 1 i hi,h 0 j hj]
  exact ⟨fun g j hj i hi => (e i j hi hj).mp (g j hj i hi),
    fun g j hj i hi => (e i j hi hj).mpr (g j hj i hi)⟩

theorem repeated_slice (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U J : Finset I) (x : I → V) :
    (iid I (p 0)).mass (fun y => repeated R U J (sides x y)) = volume p R U x ^ J.card := by
  let f (j : I) (w : V) := j ∈ J → common R U x w
  refine (block_mass (fun _ : I => p 0) f).trans ?_
  rw [← prod_subset (subset_univ J) (f:=fun i => (p 0).mass (f i)) ?_,← prod_const]
  · apply prod_congr rfl
    intro i hi
    simp only [f,hi,true_implies]
    rfl
  · intro i _ h
    simp [f,h,Law.mass,Law.av_const]

theorem repeated_low (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U J : Finset I) {L : ℝ} (n : 0 ≤ L) (B : (I → V) → Prop)
    (low : ∀ x, ¬B x → volume p R U x ≤ L) :
    (Paths.prior p).mass (fun z => ¬B (z 1) ∧ repeated R U J z) ≤ L ^ J.card := by
  rw [prior_average]
  apply Law.av_bound
  intro x
  change (iid I (p 0)).mass (fun y => ¬ B x ∧ repeated R U J (sides x y)) ≤ _
  by_cases b : B x
  · rw [Law.mass_empty _ (fun y h => h.1 b)]
    exact pow_nonneg n _
  · simp only [b,not_false_eq_true,true_and,repeated_slice]
    exact pow_le_pow_left₀ (volume_nn _ _ _ _) (low x b) _

theorem first_marginal (p : Fin 2 → Law V) (B : (I → V) → Prop) :
    (Paths.prior p).mass (fun z => B (z 1)) = (iid I (p 1)).mass B := by
  rw [prior_average]
  apply Law.av_congr
  intro x _
  change (iid I (p 0)).mass (fun _ => B x) = _
  by_cases b : B x <;> simp [b,Law.mass,Law.av_const]

theorem cap_ge_one {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {C : ℝ} (h : Atomic A p R C) :
    1 ≤ C := by
  obtain ⟨μ,_,g⟩ := h
  obtain ⟨x,_⟩ := μ.exists_pos
  have e := g (fun _ => ∅) x
  simpa [pin,Paths.price,Law.mass,Law.av_const] using e

def confined (B : (I → V) → Prop) (s : Finset I) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (B x ↔ B y)

theorem repeated_price (r : Repeats A U J) (ne : J.Nonempty)
    {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R)
    {C L : ℝ} (h : Atomic A p R C) (n : 0 ≤ L)
    (B : (I → V) → Prop) (loc : confined B U)
    (low : ∀ x, ¬B x → volume p R U x ≤ L * Paths.density p R ^ U.card) :
    Paths.density p R ^ U.card ≤ C * ((iid I (p 1)).mass B + L ^ J.card) := by
  have c := zero_le_one.trans (cap_ge_one h)
  obtain ⟨μ,a,g⟩ := h
  let F (z : Assignment 2 I V) := B (z 1)
  let G (z : Assignment 2 I V) := ¬B (z 1) ∧ repeated R U J z
  have u := event_compare μ (Paths.prior p) (sides U ∅) (g _) F
    (fun z x hz => loc _ _ (hz 1))
  have v := event_compare μ (Paths.prior p) (sides U J) (g _) G (fun z x hz =>
    and_congr (not_congr (loc _ _ (hz 1))) (repeated_local _ _ _ z x hz))
  have pu : Paths.price (paths A) (sides U ∅) = U.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ i ∈ (∅ : Finset I), paths A 0 i) + (∑ i ∈ U, paths A 1 i) = _
    rw [sum_empty,zero_add,repeat_left r ne]
  have pv : Paths.price (paths A) (sides U J) = U.card*J.card + U.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ j ∈ J, paths A 0 j) + (∑ i ∈ U, paths A 1 i) = _
    rw [repeat_right r,repeat_left r ne]
  have fu : (Paths.prior p).mass F = _ := first_marginal p B
  rw [pu,fu] at u
  rw [pv,pow_add,mul_assoc] at v
  have vg := v.trans (mul_le_mul_of_nonneg_left
    (repeated_low p R U J (mul_nonneg n (pow_nonneg hp.le _)) B low) c)
  rw [mul_pow,← pow_mul,← mul_assoc C,mul_comm (C * _)] at vg
  have lower := le_of_mul_le_mul_left vg (pow_pos hp _)
  have f : 1 ≤ μ.mass F + μ.mass G := fit_cover μ F G fun z hz =>
    or_iff_not_imp_left.mpr fun b => ⟨b,repeated_valid r R z (a z hz)⟩
  have e := mul_le_mul_of_nonneg_left f (pow_nonneg hp.le U.card)
  linarith only [e,u,lower]

end FormalResearch.Discrete.Paths.Fan
