import FormalResearch.Discrete.FanIIDFloor

/-!
# A two-price cover for arbitrary repeated rows

Charge the earlier cylinder when it is cheaper; otherwise
charge the entire satisfying event with those earlier letters.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {A : Pattern 2 I E} {C : ℝ}

theorem mixed_test (r : Repeats A U J) (ne : J.Nonempty)
    (h : Atomic A p R C) :
    Paths.density p R ^ U.card * (Paths.density p R ^ U.card)^J.card ≤
      C * (iid I (p 1)).av (fun x =>
        min ((Paths.density p R ^ U.card)^J.card) (volume p R U x ^ J.card)) := by
  let D := (Paths.density p R ^ U.card)^J.card
  let B (x : I → V) := D ≤ volume p R U x ^ J.card
  have loc : confined B U := by
    intro x y g
    have e : common R U x = common R U y := by
      funext z
      exact propext ⟨fun h i hi => g i hi ▸ h i hi,fun h i hi => (g i hi).symm ▸ h i hi⟩
    simp only [B,volume,e]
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
  rw [pv,pow_add,pow_mul,mul_comm ((Paths.density p R ^ U.card)^J.card)] at v
  have f : 1 ≤ μ.mass F + μ.mass G := fit_cover μ F G fun z hz =>
    or_iff_not_imp_left.mpr fun b => ⟨b,repeated_valid r R z (a z hz)⟩
  have eq : D * (iid I (p 1)).mass B + (Paths.prior p).mass G =
      (iid I (p 1)).av (fun x => min D (volume p R U x ^ J.card)) := by
    rw [Law.mass,← Law.av_scale,prior_average,← Law.av_add]
    apply Law.av_congr
    intro x _
    change D * (if B x then (1:ℝ) else 0) +
      (iid I (p 0)).mass (fun y => ¬B x ∧ repeated R U J (sides x y)) = _
    by_cases b : B x
    · simp [b,Law.mass,Law.av_const,min_eq_left (show D ≤ _ from b)]
    · simp only [b,not_false_eq_true,true_and,↓reduceIte,mul_zero,zero_add,
        repeated_slice,min_eq_right (not_le.mp b).le]
  change Paths.density p R ^ U.card * D ≤ C * _
  rw [← eq,mul_add C]
  have z : 0 ≤ Paths.density p R := Law.mass_nonneg _ _
  have g : 0 ≤ D := by unfold D; positivity
  have u' := mul_le_mul_of_nonneg_left u g
  have v' : Paths.density p R ^ U.card * D * μ.mass G ≤ C * (Paths.prior p).mass G := v
  have k := mul_le_mul_of_nonneg_left f (mul_nonneg (pow_nonneg z U.card) g)
  linarith only [u',v',k]

end FormalResearch.Discrete.Paths.Fan
