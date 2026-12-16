import FormalResearch.Discrete.FanTriangularPool

/-!
# Two rows pay for the whole instance

Take only the mass needed from a universal row and the
ordinary low row. This suffices at every lower active degree.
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


theorem prepaid_two_rows (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (b₀ : ¬FullMixed J.card P) (n : 0 < q) (l : q < 1)
    (s : SlotRoom (P*q) u)
    (x₀ : G₆ 0 = fun _ => True) (x₁ : G₆ 1 = commonSix)
    (y₀ : unitTop J.card P q ≤ η₆.p 0) (y₁ : P ≤ η₆.p 1) :
    Prepaid (lateSix s) G₆ J P 1 η₆.p := by
  have f := (late_six_degrees s).1
  have r : 0 < (lateSix s).mass commonSix := f.symm ▸ mul_pos hp n
  have e : (lateSix s).mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
  obtain ⟨σ,_,m⟩ := credit_row hd hp pl (f.trans_lt (mul_lt_of_lt_one_right hp l))
    (pl.le.trans_eq e.symm)
  have v : BaseCredit (lateSix s) J commonSix P σ := by
    intro S hS x
    have j := m S hS x
    rwa [e,flip_redraw hd hp pl b₀,mul_one] at j
  let A := unitTop J.card P q
  have h : 0 ≤ A := mul_nonneg hp.le (sub_nonneg.mpr (pow_le_one₀ n.le l.le))
  let C := sixWeights A (P*q^J.card) 0 0 0 0
  have ok : GoodBatch J G₆ C (sixPlans (lateSix s) σ σ σ) := by
    intro j
    fin_cases j
    · refine ⟨h,fun _ => ?_⟩
      change GoodRow J (G₆ 0) σ
      rw [x₀]
      exact fun _ _ _ _ => trivial
    · refine ⟨(mul_pos hp (pow_pos n _)).le,fun _ => ?_⟩
      change GoodRow J (G₆ 1) (iid I (restrictLaw (lateSix s) commonSix))
      rw [x₁]
      intro w hw j _
      exact ((restrict_pos r (w j)).mp (block_support hw j)).2
    all_goals exact ⟨le_rfl,fun t => False.elim (lt_irrefl _ t)⟩
  refine single_matrix hp ok ?_ ?_
  · unfold C
    rw [six_total]
    unfold A unitTop
    exact le_of_eq (by ring)
  intro S hs x
  constructor
  · intro j
    fin_cases j
    · exact (mul_le_mul_of_nonneg_left (credit_cap v hs x) h).trans
        (mul_le_mul_of_nonneg_right y₀ (leaf_nonneg _ _ _))
    · exact (common_low_charge hp n l.le f hs x).2.trans
        (mul_le_mul_of_nonneg_right y₁ (leaf_nonneg _ _ _))
    all_goals
      change 0 * _ ≤ _
      rw [zero_mul]
      exact mul_nonneg (Law.nn _ _) (leaf_nonneg _ _ _)
  rw [Fin.sum_univ_six]
  change _ + 0*leafCost P σ S x + 0*leafCost P σ S x + 0*leafCost P σ S x + 0*leafCost P σ S x ≤ _
  rw [zero_mul,add_zero,add_zero,add_zero,add_zero]
  exact pool_two_rows hd hp n l.le f v hs x
end FormalResearch.Discrete.Paths.Fan
