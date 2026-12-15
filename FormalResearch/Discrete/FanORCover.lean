import FormalResearch.Discrete.FanCoefficient

/-!
# Two binary covers for one rectangle

A satisfying assignment has all earlier letters true or all later
letters true. If later-only pins are expensive, it can be better
to charge the second event with the earlier letters also pinned.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def everyTrue (U J : Finset I) := pin (sides U J) (fun _ _ => true)

omit [Fintype I] [DecidableEq I] in
theorem everyTrue_iff {z : Assignment 2 I Bool} :
    everyTrue U J z ↔ (∀ i ∈ U, z 1 i = true) ∧ (∀ j ∈ J, z 0 j = true) := by
  constructor
  · intro h
    exact ⟨h 1,h 0⟩
  rintro ⟨a,b⟩ j
  fin_cases j
  · exact b
  exact a

theorem missed_joint (p q : Law Bool) (U J : Finset I) :
    (Paths.prior (sides p q)).mass
      (fun z => ¬everyTrue U ∅ z ∧ everyTrue ∅ J z) = (1-p.p true^U.card)*q.p true^J.card := by
  let μ : Law (Assignment 2 I Bool) := Paths.prior (sides p q)
  have f : μ.mass (fun z => ¬everyTrue U ∅ z ∧ everyTrue ∅ J z) =
      μ.mass (everyTrue ∅ J) - μ.mass (everyTrue U J) := by
    rw [Law.mass,Law.mass,Law.mass,← Law.av_sub]
    apply Law.av_congr
    intro z _
    simp only [everyTrue_iff,Finset.notMem_empty,false_implies,implies_true,and_true,true_and]
    have aux (a b : Prop) [Decidable a] [Decidable b] :
        (if ¬a ∧ b then (1:ℝ) else 0) = (if b then 1 else 0) - (if a ∧ b then 1 else 0) := by
      by_cases v : a <;> by_cases u : b <;> simp [v,u]
    exact aux (∀ i ∈ U, z 1 i = true) (∀ j ∈ J, z 0 j = true)
  unfold μ everyTrue at f
  rw [marked_mass,marked_mass,card_empty,pow_zero,one_mul] at f
  rw [sub_mul,one_mul]
  exact f

variable {A : Pattern 2 I E} {C : ℝ}

omit [DecidableEq I] in
theorem or_support (r : Repeats A U J) (z : Assignment 2 I Bool)
    (ok : fits A binary z) (h : ¬everyTrue U ∅ z) : everyTrue ∅ J z := by
  simp only [everyTrue_iff,Finset.notMem_empty,false_implies,implies_true,and_true,true_and] at h ⊢
  push Not at h
  obtain ⟨i,hi,e⟩ := h
  intro j hj
  have g : z 1 i = true ∨ z 0 j = true := repeated_valid r binary z ok j hj i hi
  exact g.resolve_left e

theorem or_covers (r : Repeats A U J) (ne : J.Nonempty) {p q : Law Bool}
    (hp : 0 < P) (e : Paths.density (sides p q) binary = P) (h : Atomic A (sides p q) binary C) :
    P^U.card ≤ C * (p.p true^U.card + P^U.card * (q.p true / P^U.card)^J.card) ∧
    P^U.card ≤ C * (p.p true^U.card + (1-p.p true^U.card) * (q.p true / P^U.card)^J.card) := by
  obtain ⟨μ,a,g⟩ := h
  let B := everyTrue U ∅
  let D := everyTrue ∅ J
  let G (z : Assignment 2 I Bool) := ¬B z ∧ D z
  have u := g (sides U ∅) (fun _ _ => true)
  have v := g (sides ∅ J) (fun _ _ => true)
  have w := event_compare μ (Paths.prior (sides p q)) (sides U J) (g _) G (by
    intro z x h
    have l := h 1
    have t := h 0
    change ∀ i ∈ U, x 1 i = z 1 i at l
    change ∀ j ∈ J, x 0 j = z 0 j at t
    simp only [G,B,D,everyTrue_iff,Finset.notMem_empty,false_implies,implies_true,and_true,true_and]
    simp +contextual [l,t])
  have pu : Paths.price (paths A) (sides U ∅) = U.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ i ∈ (∅ : Finset I), paths A 0 i) + (∑ i ∈ U, paths A 1 i) = _
    rw [sum_empty,zero_add,repeat_left r ne]
  have pv : Paths.price (paths A) (sides ∅ J) = U.card*J.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ i ∈ J, paths A 0 i) + (∑ i ∈ (∅ : Finset I), paths A 1 i) = _
    rw [sum_empty,add_zero,repeat_right r]
  have pw : Paths.price (paths A) (sides U J) = U.card*J.card + U.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ j ∈ J, paths A 0 j) + (∑ i ∈ U, paths A 1 i) = _
    rw [repeat_right r,repeat_left r ne]
  rw [e,pu,marked_mass,card_empty,pow_zero,mul_one] at u
  rw [e,pv,marked_mass,card_empty,pow_zero,one_mul] at v
  have w₁ : (Paths.prior (sides p q)).mass G = _ := missed_joint p q U J
  rw [e,pw,w₁,pow_add,mul_assoc] at w
  have z : 1 ≤ μ.mass B + μ.mass G := fit_cover μ B G fun x hx =>
    or_iff_not_imp_left.mpr fun b => ⟨b,or_support r x (a x hx) b⟩
  have t := mul_le_mul_of_nonneg_left z (pow_nonneg hp.le U.card)
  change P ^ U.card * μ.mass B ≤ _ at u
  have m : P^(U.card*J.card)*μ.mass G ≤ C * q.p true^J.card :=
    (mul_le_mul_of_nonneg_left (μ.mass_le (B:=D) (fun _ h => h.2))
      (pow_nonneg hp.le _)).trans v
  constructor
  · have l : μ.mass G ≤ C * (q.p true / P^U.card)^J.card := by
      rw [div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm]
      exact m
    linarith only [t,u,mul_le_mul_of_nonneg_left l (pow_nonneg hp.le U.card)]
  have l : P^U.card * μ.mass G ≤ C * ((1-p.p true^U.card)*(q.p true / P^U.card)^J.card) := by
    rw [div_pow,← pow_mul,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm]
    exact w
  linarith only [t,u,l]

end FormalResearch.Discrete.Paths.Fan
