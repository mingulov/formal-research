import FormalResearch.Discrete.FanMarginSpread

/-!
# One perturbation for all active degrees

Choose a common exceptional-row weight small enough for each
component with strict slack. At the other degrees the crossed
instance already has a unit guarantee.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}


omit [DecidableEq I] in
theorem margin_choice {m : I → ℕ} (hp : 0 < P) (hi : 2 ≤ m i) (r : Room (m i) P q a) :
    ∃ τ : ℝ, MarginRoom P a τ ∧
      ∀ j, 2 ≤ m j → a + P*q^(m j) < P → MarginSpare (m j) P q a τ := by
  let S := univ.filter (fun j => 2 ≤ m j ∧ a+P*q^(m j)<P)
  let f (j : I) := (P-(a+P*q^(m j)))/(2*m j)
  have s : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi,r.2.2.2.2.2⟩⟩
  obtain ⟨j,hj,b⟩ := exists_min_image S f s
  obtain ⟨_,u,v⟩ := mem_filter.mp hj
  have n : 0 < f j := div_pos (sub_pos.mpr v) (by positivity)
  have l := r.2.2.2.1
  let τ := min ((1-a-P)/4) (f j)
  have p : 0 < τ := lt_min (by linarith) n
  refine ⟨τ,⟨hp,r.2.2.1,p,?_⟩,?_⟩
  · linarith only [show τ ≤ (1-a-P)/4 from min_le_left _ _,l]
  intro z hz h
  have t := (show τ ≤ f j from min_le_right _ _).trans
    (b z (mem_filter.mpr ⟨mem_univ _,hz,h⟩))
  unfold f at t
  unfold MarginSpare
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*(m z:ℝ))).mp t]

theorem margin_unit (hp : 0 < P) (qn : 0 < q) (y : P < 1-universalShare P q)
    (h : P ≤ universalShare P q + P*q^d) : orValue d P q = 1 := by
  rw [orValue]
  split
  · rw [orCost,min_eq_left (le_mul_of_one_le_left
      (pow_nonneg qn.le d) ((one_le_div hp).mpr y.le)),min_eq_left]
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul,mul_comm (q^d)]
    exact h
  rfl

theorem margin_improves (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (pl : P < 1)
    (w : Room J.card P q a) (g : MarginRoom P a τ) (s : SlotRoom (P*q) u)
    (h : MarginSpare J.card P q a τ)
    (k : Atomic D (sides (earlySix g) (lateSix s)) (predicateSix blockSix) C) :
    ∃ c, Atomic D (sides (earlySix g) (lateSix s)) (predicateSix spreadSix) c ∧ c < C := by
  have t := w.2.2.2.2.1
  have n := block_offer_pos J.card g s w.1
  have v := offer_gap hd g s
  have b := (inv_le_iff_one_le_mul₀ n).mpr (aligned_offer r g s t k)
  exact ⟨_,star_prepaid r g.1 pl (n.trans v) (matched_six g s t).2.1
    (spread_prepaid hd pl w g s h),((inv_lt_inv₀ (n.trans v) n).mpr v).trans_le b⟩
end FormalResearch.Discrete.Paths.Fan
