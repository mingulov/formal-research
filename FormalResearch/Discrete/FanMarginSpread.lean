import FormalResearch.Discrete.FanMarginMatrix

/-!
# Retaining both single-slot gains

A common draw and two escape-only draws serve the three low rows
with positive allocations. All six earlier prior masses are positive.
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


theorem spread_prepaid (hd : 2 ≤ J.card) (pl : P < 1)
    (r : Room J.card P q a) (g : MarginRoom P a τ) (s : SlotRoom (P*q) u)
    (h : MarginSpare J.card P q a τ) :
    Prepaid (lateSix s) spreadSix J P (spreadOffer J.card P q a τ u) (earlySix g).p := by
  obtain ⟨f,_,b,c,_,t,t'⟩ := late_six_degrees s
  obtain ⟨σ,v⟩ := common_credit hd g.1 pl r f
  obtain ⟨ρ,y⟩ := escape_plan hd g.1 r.1 r.2.1.le s b t
  obtain ⟨χ,z⟩ := escape_plan hd g.1 r.1 r.2.1.le s c t'
  refine single_matrix g.1 (six_batch (σ:=σ) hd g s r.1 y.1 z.1)
    (six_total_offer _ g.1 _ _ _ _).le ?_
  intro S hs x
  constructor
  · intro j
    fin_cases j
    · exact mul_le_mul_of_nonneg_left (credit_cap v hs x) g.2.1.le
    · exact (common_low_charge g.1 r.1 r.2.1.le f hs x).2
    · exact (mul_assoc _ _ _).le.trans
        (mul_le_mul_of_nonneg_left (y.2.1 S hs x) g.2.2.1.le)
    · exact (mul_assoc _ _ _).le.trans
        (mul_le_mul_of_nonneg_left (z.2.1 S hs x) g.2.2.1.le)
    all_goals
      change 0 * _ ≤ _
      rw [zero_mul]
      exact mul_nonneg (Law.nn _ _) (leaf_nonneg _ _ _)
  rw [Fin.sum_univ_six]
  change _ + 0*leafCost P σ S x + 0*leafCost P σ S x ≤ _
  rw [zero_mul,add_zero,add_zero]
  exact pooled_escape hd g.1 r g.2.2.1 h f v y z hs x

theorem block_offer_pos (d : ℕ) (g : MarginRoom P a τ) (s : SlotRoom (P*q) u)
    (qn : 0 < q) : 0 < blockOffer d P q a τ u := by
  have n := div_nonneg (sub_nonneg.mpr s.2.1.le) g.1.le
  have t : (P*q-2*u)/P ≤ q := (div_le_iff₀ g.1).mpr (by linarith only [s.1])
  exact add_pos_of_pos_of_nonneg (add_pos (div_pos g.2.1 g.1) (pow_pos qn _))
    (mul_nonneg (div_nonneg g.2.2.1.le g.1.le) (sub_nonneg.mpr (pow_le_pow_left₀ n t _)))

theorem offer_gap (hd : 2 ≤ d) (g : MarginRoom P a τ) (s : SlotRoom (P*q) u) :
    blockOffer d P q a τ u < spreadOffer d P q a τ u := by
  have t := mul_lt_mul_of_pos_left (two_slots hd g.1 s) (div_pos g.2.2.1 g.1)
  unfold blockOffer spreadOffer escapeWeight
  rw [mul_div_assoc 2]
  linarith only [t]
end FormalResearch.Discrete.Paths.Fan
