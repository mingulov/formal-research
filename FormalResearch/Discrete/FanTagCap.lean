import FormalResearch.Discrete.FanOneSide

/-!
# A three-part test for repeated rows

A special symbol is charged to just one earlier pin. The less
frequent event of a collision may use the full earlier price.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {A : Pattern 2 I E} {U J : Finset I} {C : ℝ}

def occurs (U : Finset I) (B : V → Prop) (x : I → V) : Prop := ∃ i : ↥U, B (x i.val)

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem occurs_local (U : Finset I) (B : V → Prop) : confined (occurs U B) U := by
  intro x y g
  unfold occurs
  simp only [g _ (Subtype.property _)]

theorem tag_price (r : Repeats A U J) (ne : J.Nonempty)
    {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R)
    (μ : Law (Assignment 2 I V)) (fees : ∀ T a,
      (Paths.density p R)^(Paths.price (paths A) T) * μ.mass (pin T a) ≤
        C * (Paths.prior p).mass (pin T a)) (B : V → Prop) :
    μ.mass (fun z => occurs U B (z 1)) ≤ C * ((U.card:ℝ)*(p 1).mass B / Paths.density p R) := by
  let F (i : ↥U) (z : Assignment 2 I V) := B (z 1 i.val)
  obtain ⟨j,hj⟩ := ne
  have one (i : ↥U) : μ.mass (F i) ≤ C * (p 1).mass B / Paths.density p R := by
    have e := event_compare μ (Paths.prior p) (sides {i.val} ∅) (fees _) (F i) (by
      intro z x h
      unfold F
      rw [h 1 i.val (by change i.val ∈ ({i.val} : Finset I); simp)])
    have key : Paths.price (paths A) (sides {i.val} ∅) = 1 := by
      rw [Paths.price,Fin.sum_univ_two]
      change (∑ i ∈ (∅ : Finset I), paths A 0 i) + (∑ a ∈ ({i.val} : Finset I), paths A 1 a) = _
      rw [sum_empty,zero_add,sum_singleton]
      exact active_price (show i.val ∈ parents A j by rw [r j hj]; exact i.property)
    have g : (Paths.prior p).mass (F i) = (p 1).mass B :=
      (first_marginal p (fun x : I → V => B (x i.val))).trans (iid_slot _ _ _)
    rw [key,pow_one,g,mul_comm (Paths.density p R)] at e
    exact (le_div_iff₀ hp).mpr e
  refine (μ.mass_any F).trans ((sum_le_sum (fun i _ => one i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  ring

theorem split_charge (r : Repeats A U J) (ne : J.Nonempty)
    {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R)
    {C L : ℝ} (h : Atomic A p R C) (n : 0 ≤ L)
    (H : V → Prop) (B : (I → V) → Prop) (loc : confined B U)
    (low : ∀ x, ¬(B x ∨ occurs U H x) → volume p R U x ≤ L * Paths.density p R ^ U.card) :
    1 ≤ C * ((U.card:ℝ)*(p 1).mass H / Paths.density p R +
      ((iid I (p 1)).mass B + L ^ J.card)/Paths.density p R^U.card) := by
  have c := zero_le_one.trans (cap_ge_one h)
  obtain ⟨μ,a,g⟩ := h
  let F (z : Assignment 2 I V) := B (z 1)
  let D (x : I → V) := B x ∨ occurs U H x
  have det : confined D U := fun x y h => or_congr (loc x y h) (occurs_local U H x y h)
  let G (z : Assignment 2 I V) := ¬D (z 1) ∧ repeated R U J z
  have u := event_compare μ (Paths.prior p) (sides U ∅) (g _) F
    (fun z x hz => loc _ _ (hz 1))
  have v := event_compare μ (Paths.prior p) (sides U J) (g _) G (fun z x hz =>
    and_congr (not_congr (det _ _ (hz 1))) (repeated_local _ _ _ z x hz))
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
    (repeated_low p R U J (mul_nonneg n (pow_nonneg hp.le _)) D low) c)
  rw [mul_pow,← pow_mul,← mul_assoc C,mul_comm (C * _)] at vg
  have lower := le_of_mul_le_mul_left vg (pow_pos hp _)
  let S (z : Assignment 2 I V) := occurs U H (z 1)
  have f : 1 ≤ μ.mass S + (μ.mass F + μ.mass G) := by
    refine le_trans (fit_cover μ S (fun z => F z ∨ G z) ?_) (add_le_add_right ?_ _)
    · intro z hz
      by_cases hs : S z
      · exact Or.inl hs
      by_cases hf : F z
      · exact Or.inr (Or.inl hf)
      exact Or.inr (Or.inr ⟨not_or.mpr ⟨hf,hs⟩,repeated_valid r R z (a z hz)⟩)
    rw [Law.mass,Law.mass,Law.mass,← Law.av_add]
    apply μ.av_le
    intro z
    by_cases h : F z <;> by_cases k : G z <;> simp [h,k]
  rw [mul_add C,← mul_div_assoc C (_ + _)]
  refine f.trans (add_le_add (tag_price r ne hp μ g H) ?_)
  rw [le_div_iff₀ (pow_pos hp _)]
  linarith only [u,lower]

end FormalResearch.Discrete.Paths.Fan
