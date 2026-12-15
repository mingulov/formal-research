import FormalResearch.Discrete.FanBandUpper

/-!
# A cover by overlapping bicliques inside arbitrary patterns
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}
variable {κ : Type} [DecidableEq κ] {S : Finset κ} {L H : κ → Finset I} {W : ℕ}
variable {ν : Law (Assignment 2 I Bool)} {α β : Law Bool} {a b : ℝ}

/-- Neither the rectangles nor their parent sets need be components.
Only the sizes of unions have to grow at the indicated rates. -/
structure BandPackets (A : Pattern 2 I E) (S : Finset κ) (L H : κ → Finset I)
    (W D : ℕ) : Prop where
  rows : ∀ i ∈ S, ∀ j ∈ H i, L i ⊆ parents A j ∧ (parents A j).card ≤ 2*W
  left : ∀ T ⊆ S, W*T.card ≤ D*(T.biUnion L).card
  right : ∀ T ⊆ S, 2*T.card ≤ (T.biUnion H).card

omit [DecidableEq I] in
theorem band_pin_price (l : ∀ j ∈ J, (parents A j).card ≤ 2*W) (U : Finset I) :
    Paths.price (paths A) (sides U J) ≤ U.card + 2*W*J.card := by
  rw [Paths.price,Fin.sum_univ_two,add_comm]
  apply Nat.add_le_add
  · change ∑ i ∈ U, paths A 1 i ≤ U.card
    refine le_trans (sum_le_sum (g:=fun _ => 1) ?_) (by simp)
    intro i _
    rw [earlier_price]
    split <;> omega
  change ∑ i ∈ J, paths A 0 i ≤ 2*W*J.card
  refine le_trans (sum_le_sum (g:=fun _ => 2*W) ?_) (by simp [Nat.mul_comm])
  exact fun j hj => (later_price _ _).trans_le (l j hj)

theorem band_pin_cost (hp : 0 < P) (pl : P ≤ 1)
    (h : ∀ T a, P^Paths.price (paths A) T * ν.mass (pin T a) ≤
      C * (Paths.prior (sides α β)).mass (pin T a))
    (l : ∀ j ∈ J, (parents A j).card ≤ 2*W) (U : Finset I) :
    ν.mass (everyTrue U J) ≤ C * ((α.p true/P)^U.card * (β.p true/P^(2*W))^J.card) := by
  have m := h (sides U J) (fun _ _ => true)
  rw [marked_mass] at m
  rw [div_pow,div_pow,div_mul_div_comm,← pow_mul,← pow_add,← mul_div_assoc,
    le_div_iff₀ (pow_pos hp _),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le pl (band_pin_price l U)) (Law.mass_nonneg _ _)).trans m

theorem band_choice {j : κ} (l : ∀ k ∈ H j, L j ⊆ parents A k)
    (u : ∀ z, 0 < ν.p z → fits A binary z) (M N : Finset κ) :
    ν.mass (everyTrue (M.biUnion L) (N.biUnion H)) ≤
      ν.mass (everyTrue ((insert j M).biUnion L) (N.biUnion H)) +
      ν.mass (everyTrue (M.biUnion L) ((insert j N).biUnion H)) := by
  rw [Law.mass,Law.mass,Law.mass,← Law.av_add]
  apply av_support_le
  intro z hz
  have f : (∀ i ∈ L j, z 1 i = true) ∨ (∀ k ∈ H j, z 0 k = true) := by
    by_cases q : ∀ i ∈ L j, z 1 i = true
    · exact Or.inl q
    push Not at q
    obtain ⟨i,hi,ne⟩ := q
    right
    intro k hk
    obtain ⟨e,r,v⟩ := mem_row.mp (l k hk hi)
    have a : z 1 (A 1 e) = true ∨ z 0 (A 0 e) = true := u z hz e
    rw [r,v] at a
    exact a.resolve_left ne
  simp only [everyTrue_iff,biUnion_insert,mem_union,or_imp,forall_and]
  split_ifs <;> first | norm_num1; done | tauto

end FormalResearch.Discrete.Paths.Fan
