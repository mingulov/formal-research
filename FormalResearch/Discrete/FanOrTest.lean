import FormalResearch.Discrete.FanMultiHit

/-!
# Two necessary binary tests for a fixed-density star

Here q is the low row degree divided by the target density P.
The high row of the binary OR relation is universal.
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


def universalShare (P q : ℝ) := (P-P*q)/(1-P*q)

def orCost (d : ℕ) (P q : ℝ) :=
  let a := universalShare P q
  a/P + min (q^d) ((1-a)/P * q^d)

def StarBudget (d : ℕ) (P W : ℝ) :=
  W ≤ 1 ∧ ∀ q ∈ Set.Icc (0:ℝ) 1, W ≤ orCost d P q

theorem share_spec (hp : 0 < P) (pl : P < 1) (_n : 0 ≤ q) (l : q ≤ 1) :
    let a := universalShare P q
    0 ≤ a ∧ a ≤ 1 ∧ a+(1-a)*(P*q) = P := by
  intro a
  have b := mul_le_of_le_one_right hp.le l
  have z := sub_pos.mpr (b.trans_lt pl)
  refine ⟨div_nonneg (sub_nonneg.mpr b) z.le,(div_le_one z).mpr (by linarith),?_⟩
  have e : a*(1-P*q) = P-P*q := div_mul_cancel₀ _ z.ne'
  linarith only [e]

theorem test_star (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    StarBudget d P (inversePrice 1 d P) := by
  refine ⟨(inverse_bounds le_rfl hd hp pl).2,?_⟩
  intro q h
  obtain ⟨n,l,e⟩ := share_spec hp pl h.1 h.2
  have z := or_floor le_rfl hd hp pl n l (mul_nonneg hp.le h.1)
    ((mul_le_of_le_one_right hp.le h.2).trans pl.le) e
  simp only [pow_one,mul_div_cancel_left₀ _ hp.ne'] at z
  unfold orCost inversePrice
  dsimp only
  rw [min_def]
  split
  · rw [div_add' _ _ _ hp.ne',le_div_iff₀ hp]
    linarith only [z.1]
  · rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hp]
    linarith only [z.2]

theorem test_extend (budget : StarBudget d P W) (hp : 0 < P) (pl : P < 1)
    (n : 0 ≤ q) (l : q ≤ 1) (an : 0 ≤ a) (cl : c ≤ 1)
    (e : a*c+(1-a)*(P*q) = P) :
    W ≤ a/P + q^d ∧ W ≤ a/P + (1-a)/P * q^d := by
  let v := universalShare P q
  have z : v ≤ a := by
    have t := sub_pos.mpr ((mul_le_of_le_one_right hp.le l).trans_lt pl)
    exact (div_le_iff₀ t).mpr (by linarith only [e,mul_le_of_le_one_right an cl])
  have g : W ≤ v/P + min (q^d) ((1-v)/P * q^d) := budget.2 q ⟨n,l⟩
  constructor
  · exact g.trans (add_le_add (div_le_div_of_nonneg_right z hp.le) (min_le_left _ _))
  refine g.trans ((add_le_add_right (min_le_right _ _) _).trans ?_)
  rw [div_mul_eq_mul_div,← add_div,div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr (pow_le_one₀ (n:=d) n l))]) hp.le

end FormalResearch.Discrete.Paths.Fan
