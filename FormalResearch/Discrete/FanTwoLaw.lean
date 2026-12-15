import FormalResearch.Discrete.FanSplitLaw

/-!
# Two-row conditional offers

Treat the row already chosen as a pin costing one extra factor P.
The last constraint leaves the row unobserved, hence has no such factor.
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


def leafCost (P : ℝ) (μ : Law (I → V)) (S : Finset I) (x : I → V) :=
  P^S.card * μ.mass (onSet S x)

def leafPrior (β : Law V) (S : Finset I) (x : I → V) :=
  ∏ i ∈ S, β.p (x i)

omit [Fintype I] [DecidableEq I] in
theorem leaf_nonneg (β : Law V) (S : Finset I) (x : I → V) : 0 ≤ leafPrior β S x :=
  prod_nonneg fun _ _ => β.nn _

def Offers (β : Law V) (F H : V → Prop) (J : Finset I) (P W a : ℝ) :=
  ∃ A L : ℝ, ∃ μ ν : Law (I → V), 0 ≤ A ∧ 0 ≤ L ∧ W ≤ A+L ∧
    (∀ x, 0 < A → 0 < μ.p x → ∀ i ∈ J, H (x i)) ∧
    (∀ x, 0 < L → 0 < ν.p x → ∀ i ∈ J, F (x i)) ∧
    ∀ S ⊆ J, ∀ x, P*A*leafCost P μ S x ≤ a*leafPrior β S x ∧
      P*L*leafCost P ν S x ≤ (1-a)*leafPrior β S x ∧
      A*leafCost P μ S x + L*leafCost P ν S x ≤ leafPrior β S x

theorem leaf_restricted_cost (bp : 0 < β.mass F) (S : Finset I) (x : I → V) :
    leafCost (β.mass F) (iid I (restrictLaw β F)) S x ≤ leafPrior β S x := by
  rw [leafCost,iid,onSet_prob,← prod_const,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => mul_nonneg bp.le ((restrictLaw β F).nn _))
    (fun _ _ => by rw [mul_comm]; exact restrict_bound bp _)

theorem low_charge (hp : 0 < P) (bp : 0 < β.mass F) (hk : S.card ≤ d) (x : I → V) :
    (β.mass F/P)^d * leafCost P (iid I (restrictLaw β F)) S x ≤
      (β.mass F/P)^(d-S.card)*leafPrior β S x := by
  have n := div_nonneg bp.le hp.le
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hk,pow_add]
  rw [mul_assoc,leafCost,← mul_assoc ((β.mass F/P)^S.card),← mul_pow,div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left (leaf_restricted_cost bp S x) (pow_nonneg n _)

theorem low_matched (bp : 0 < β.mass F) (x : I → V)
    (h : (iid I (restrictLaw β F)).mass (onSet S x) ≠ 0) : ∀ i ∈ S, F (x i) := by
  rw [iid,onSet_prob] at h
  intro i hi
  exact ((restrict_pos bp _).mp ((restrictLaw β F).nn _ |>.lt_of_ne
    (prod_ne_zero_iff.mp h i hi).symm)).2

theorem offer_high (hp : 0 < P) (pa : P ≤ a) (al : a ≤ 1) (cp : P ≤ β.mass H)
    (budget : W ≤ 1) (F : V → Prop) (J : Finset I) : Offers β F H J P W a := by
  have c := hp.trans_le cp
  refine ⟨1,0,iid I (restrictLaw β H),iid I β,zero_le_one,le_rfl,by simpa using budget,
    fun x _ hx i _ => ((restrict_pos c _).mp (block_support hx i)).2,by simp,?_⟩
  intro S _ x
  have e : leafCost P (iid I (restrictLaw β H)) S x ≤ leafPrior β S x :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le cp _) (Law.mass_nonneg _ _)).trans
      (leaf_restricted_cost c S x)
  simp only [mul_one,mul_zero,zero_mul,one_mul,add_zero]
  exact ⟨mul_le_mul pa e (mul_nonneg (pow_nonneg hp.le _) (Law.mass_nonneg _ _))
    (hp.le.trans pa),mul_nonneg (sub_nonneg.mpr al) (leaf_nonneg _ _ _),e⟩
end FormalResearch.Discrete.Paths.Fan
