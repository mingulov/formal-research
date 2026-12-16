import FormalResearch.Discrete.FanStarUnit

/-!
# The spread law reaches the unit cap

Pay the entire empty-pin budget. Every nonempty proper
common pin uses the strict interior slack.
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

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}


theorem flip_prepaid (hd : 2 ≤ J.card) (pl : P < 1)
    (b₀ : ¬FullMixed J.card P) (r : FlipWindow J.card P q)
    (g₀ : FlipRoom P (P*q) a τ u) (s : SlotRoom (P*q) u) (t₀ : a = exactHigh J.card P q τ u)
    (h : InternalSpare J.card P q a τ) :
    Prepaid (lateSix s) (trimSix spreadSix) J P 1 (exactSix g₀).p := by
  obtain ⟨f,_,b,c,_,t,t'⟩ := late_six_degrees s
  have g := g₀.1
  have t₁ : spreadOffer J.card P q a τ u = 1 := t₀.symm ▸ spread_exact _ g.1 q τ u
  have n : (lateSix s).mass commonSix < P :=
    f.trans_lt (mul_lt_of_lt_one_right g.1 r.2.1)
  have e : (lateSix s).mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
  obtain ⟨σ,_,m⟩ := credit_row hd g.1 pl n (pl.le.trans_eq e.symm)
  have v : BaseCredit (lateSix s) J commonSix P σ := by
    intro S hS x
    have j := m S hS x
    rwa [e,flip_redraw hd g.1 pl b₀,mul_one] at j
  obtain ⟨ρ,y⟩ := escape_plan hd g.1 r.1 r.2.1.le s b t
  obtain ⟨χ,z⟩ := escape_plan hd g.1 r.1 r.2.1.le s c t'
  have ok := six_batch (σ:=σ) hd g s r.1 y.1 z.1
  have ok' : GoodBatch J (trimSix spreadSix) (sixCharges J.card P q a τ u)
      (sixPlans (lateSix s) σ ρ χ) := by
    intro j
    refine ⟨(ok j).1,fun k => ?_⟩
    have l : j ≠ 5 := by
      rintro rfl
      exact lt_irrefl (0:ℝ) k
    rw [trimSix,if_neg l]
    exact (ok j).2 k
  have w := six_total_offer J.card g.1 q a τ u
  rw [t₁] at w
  refine single_matrix g.1 ok' w.le ?_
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
  rcases S.eq_empty_or_nonempty with l|l
  · subst S
    simp [leafCost,leafPrior,Law.mass,onSet,Law.av_const,sixCharges,sixWeights]
    rw [t₀,exactHigh,unitTop]
    linarith
  exact pooled_escape_at hd g.1 r.1 r.2.1.le g.2.1 g.2.2.1 h.1
    (h.2 _ (card_pos.mpr l)) f v y z hs x

end FormalResearch.Discrete.Paths.Fan
