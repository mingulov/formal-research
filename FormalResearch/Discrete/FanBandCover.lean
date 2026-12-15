import FormalResearch.Discrete.FanBandPackets

/-!
# Charging all simultaneous binary choices by the sizes of their unions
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

theorem band_overlap (d : 0 < D) {r : ℝ} (hr : 0 ≤ r) (ur : r ≤ 1) (ha : 0 ≤ a)
    (z : r^W ≤ a^D) {m t : ℕ} (l : W*m ≤ D*t) : r^t ≤ a^m := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg hr t) (pow_nonneg ha m) d.ne').mp
  rw [← pow_mul,mul_comm t,← pow_mul,mul_comm m,pow_mul a D m]
  exact (pow_le_pow_of_le_one hr ur l).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hr _) z m)

omit [DecidableEq κ] in
theorem band_terminal (g : BandPackets A S L H W D) (d : 0 < D)
    (hp : 0 < P) (pl : P ≤ 1) (c : 0 ≤ C)
    (a₀ : 0 ≤ a) (l : α.p true/P ≤ 1) (a₁ : (α.p true/P)^W ≤ a^D)
    (r : β.p true/P^(2*W) ≤ 1) (b₁ : (β.p true/P^(2*W))^2 ≤ b)
    (h : ∀ T a, P^Paths.price (paths A) T * ν.mass (pin T a) ≤
      C * (Paths.prior (sides α β)).mass (pin T a))
    {M N : Finset κ} (m : M ⊆ S) (n : N ⊆ S) :
    ν.mass (everyTrue (M.biUnion L) (N.biUnion H)) ≤ C * (a^M.card*b^N.card) := by
  have t : ∀ j ∈ N.biUnion H, (parents A j).card ≤ 2*W := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    exact (g.rows i (n hi) j hj).2
  have y := div_nonneg (β.nn true) (pow_nonneg hp.le (2*W))
  refine (band_pin_cost hp pl h t _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (band_overlap d (div_nonneg (α.nn true) hp.le) l a₀ a₁ (g.left M m)) ?_
      (pow_nonneg y _) (pow_nonneg a₀ _)) c)
  exact (pow_le_pow_of_le_one y r (g.right N n)).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg y _) b₁ _)

theorem band_expand (g : BandPackets A S L H W D)
    (u : ∀ z, 0 < ν.p z → fits A binary z)
    (h : ∀ M ⊆ S, ∀ N ⊆ S,
      ν.mass (everyTrue (M.biUnion L) (N.biUnion H)) ≤ C * (a^M.card*b^N.card))
    (T : Finset κ) (t : T ⊆ S) (M N : Finset κ) (m : M ⊆ S) (n : N ⊆ S)
    (l : Disjoint T M) (r : Disjoint T N) :
    ν.mass (everyTrue (M.biUnion L) (N.biUnion H)) ≤ C * (a^M.card*b^N.card)*(a+b)^T.card := by
  induction T using Finset.induction_on generalizing M N with
  | empty => simpa using h M m N n
  | @insert i T k ih =>
    have v := t (mem_insert_self i T)
    have w : T ⊆ S := fun _ hj => t (mem_insert_of_mem hj)
    obtain ⟨s₁,s₂⟩ := disjoint_insert_left.mp l
    obtain ⟨t₁,t₂⟩ := disjoint_insert_left.mp r
    have f := ih w (insert i M) N (insert_subset v m) n
      (disjoint_insert_right.mpr ⟨k,s₂⟩) t₂
    have q := ih w M (insert i N) m (insert_subset v n)
      s₂ (disjoint_insert_right.mpr ⟨k,t₂⟩)
    refine (band_choice (A:=A) (j:=i) (fun j hj => (g.rows i v j hj).1) u M N).trans
      ((add_le_add f q).trans_eq ?_)
    rw [card_insert_of_notMem s₁,card_insert_of_notMem t₁,card_insert_of_notMem k,
      pow_succ,pow_succ,pow_succ]
    ring

theorem band_cover (g : BandPackets A S L H W D) (d : 0 < D)
    (hp : 0 < P) (pl : P ≤ 1) (e : Paths.density (sides α β) binary = P)
    (a₀ : 0 ≤ a) (l : α.p true/P ≤ 1) (a₁ : (α.p true/P)^W ≤ a^D)
    (r : β.p true/P^(2*W) ≤ 1) (b₁ : (β.p true/P^(2*W))^2 ≤ b)
    (h : Atomic A (sides α β) binary C) : 1 ≤ C * (a+b)^S.card := by
  have c := zero_le_one.trans (cap_ge_one h)
  obtain ⟨μ,u,v⟩ := h
  simp only [e] at v
  have z := band_expand g u
    (fun _ m _ n => band_terminal g d hp pl c a₀ l a₁ r b₁ v m n)
    S (Subset.refl _) ∅ ∅ (empty_subset _) (empty_subset _) (by simp) (by simp)
  simpa [Law.mass,everyTrue_iff,Law.av_const] using z

end FormalResearch.Discrete.Paths.Fan
