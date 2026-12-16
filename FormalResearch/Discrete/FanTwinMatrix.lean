import FormalResearch.Discrete.FanTwinLow

/-!
# All cylinders for the crossing instance

The ordinary contributions pay their shares of the later prior.
The last low row uses the common margin and its own center budget.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


theorem high_four_good (ν : Law (I → Fin 4)) (an : 0 ≤ a) (J : Finset I) :
    GoodBatch J crossed (quadWeights a 0 0 0) (fun _ => ν) := by
  intro i
  refine ⟨quad_nonneg an le_rfl le_rfl le_rfl i,?_⟩
  fin_cases i
  · exact fun _ _ _ _ _ => Or.inl rfl
  all_goals exact fun h => False.elim (lt_irrefl _ h)

def enhanced (d : ℕ) (P q a : ℝ) (β : Law (Fin 4)) :=
  (a+P*q^d+extraWeight d P q a β 1)/P

theorem crossing_prepaid (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (g : Room J.card P q a) (s : η₄.mass sideA = P*q) (t : η₄.mass sideB = P*q) :
    Prepaid η₄ crossed J P (enhanced J.card P q a η₄) (earlyFour hp g).p := by
  obtain ⟨ν,n⟩ := twin_credit hd hp pl g s t
  refine matrix_prepaid hp (high_four_good ν g.2.2.1.le J) (low_four_good hp g s t) ?_ ?_
  · rw [enhanced,mul_div_cancel₀ _ hp.ne',quad_sum,payouts,quad_sum]
    exact le_of_eq (by ring)
  intro S hs x
  let k := S.card
  let d := J.card
  let c := matchShare S x
  let Y := leafPrior η₄ S x
  let m := P/2*q^d
  let l := extraWeight d P q a η₄ 1
  let A := iid I (restrictLaw η₄ sideA)
  let B := iid I (restrictLaw η₄ sideB)
  let Z := iid I (fixedLetter (1:Fin 4))
  have hk := card_le_card hs
  have y : 0 ≤ Y := leaf_nonneg _ _ _
  obtain ⟨cn,cl,miss⟩ := share_margin S x
  obtain ⟨aa,aa'⟩ := twin_low_cost hk hp g.1 g.2.1 s x
  obtain ⟨bb,bb'⟩ := twin_low_cost hk hp g.1 g.2.1 t x
  have v := n S hs x
  constructor
  · intro j
    fin_cases j
    · change a*leafCost P ν S x + 0*leafCost P (iid I η₄) S x ≤ a*Y
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (v.trans
        (mul_le_of_le_one_right y (sub_le_self _ (mul_nonneg (by positivity) cn)))) g.2.2.1.le
    · change 0*leafCost P ν S x + m*leafCost P A S x ≤ P/2*Y
      rw [zero_mul,zero_add]
      exact aa
    · change 0*leafCost P ν S x + m*leafCost P B S x ≤ (1-a)/2*Y
      rw [zero_mul,zero_add]
      exact bb.trans (mul_le_mul_of_nonneg_right (by linarith [g.2.2.2.1]) y)
    · change 0*leafCost P ν S x + l*leafCost P Z S x ≤ (1-a-P)/2*Y
      rw [zero_mul,zero_add]
      exact (fixed_word_bound hd hk hp pl g η₄ 1 x).trans
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) y)
  rw [Fin.sum_univ_four]
  change a*leafCost P ν S x + 0*leafCost P (iid I η₄) S x +
    (0*leafCost P ν S x + m*leafCost P A S x) + (0*leafCost P ν S x + m*leafCost P B S x) +
    (0*leafCost P ν S x + l*leafCost P Z S x) ≤ P*Y
  simp only [zero_mul,zero_add,add_zero]
  refine le_trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left v g.2.2.1.le) aa') bb') le_rfl) ?_
  refine le_trans (le_of_eq ?_) (reserved_charge hd hk hp pl g cn cl η₄ 1 x miss)
  unfold twoCharge matchShare
  ring
end FormalResearch.Discrete.Paths.Fan
