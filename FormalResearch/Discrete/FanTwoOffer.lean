import FormalResearch.Discrete.FanTwoLaw

/-!
# All cylinders for arbitrary two-row instances

The mixture need not spend its full probability mass. Quantify
its guarantees before normalizing, so they can be added later.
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


theorem offer_pair_for (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (budget : RowBudget J.card P W a (β.mass F)) (an : 0 ≤ a) (al : a ≤ 1)
    (bl : β.mass F < P) (cp : P < β.mass H)
    (e : a*β.mass H+(1-a)*β.mass F = P) : Offers β F H J P W a := by
  rcases le_or_gt P a with pa|pa
  · exact offer_high hp pa al cp.le budget.1 _ _
  obtain ⟨bp,u,y,un,ul,ut,yn,yt,wt,r⟩ :=
    star_plan_for hd hp pl budget an pa bl cp (Law.mass_one _ _) e
  have dp : (0:ℝ) < J.card := by positivity
  let θ := u/J.card
  have n : 0 ≤ θ := div_nonneg un dp.le
  have t : J.card*θ ≤ 1 := by unfold θ; rwa [mul_div_cancel₀ _ dp.ne']
  have θb : θ*β.mass F ≤ β.mass H-P := by
    unfold θ
    rw [div_mul_eq_mul_div,div_le_iff₀ dp,mul_comm (β.mass H-P)]
    exact ut
  obtain ⟨γ,ν,gs,vs,base,step⟩ := high_letters hp cp bl n θb
  let μ := mandatory J γ ν n t
  let ζ := iid I (restrictLaw β F)
  let q := β.mass F/P
  have qn : 0 ≤ q := div_nonneg bp.le hp.le
  have ql : q ≤ 1 := (div_le_one hp).mpr bl.le
  have av := div_nonneg an hp.le
  refine ⟨a/P,y*q^J.card,μ,ζ,av,mul_nonneg yn (pow_nonneg qn _),wt,?_,?_,?_⟩
  · intro x _ h i _
    rcases mandatory_support n t x h i with g|g
    · exact gs _ g
    · exact (vs _ g).1
  · exact fun x _ h i _ => ((restrict_pos bp _).mp (block_support h i)).2
  intro S g x
  have hk := card_le_card g
  have bn := leaf_nonneg β S x
  have h : leafCost P μ S x ≤ leafPrior β S x := mandatory_cap hp n t g base step x
  have l : y*q^J.card * leafCost P ζ S x ≤ y*q^(J.card-S.card) * leafPrior β S x := by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (low_charge hp bp hk x) yn
  refine ⟨by rw [mul_div_cancel₀ _ hp.ne']; exact mul_le_mul_of_nonneg_left h an,?_,?_⟩
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left l hp.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (mul_nonneg hp.le yn) (pow_le_one₀ qn ql)).trans yt) bn
  by_cases z : ζ.mass (onSet S x) = 0
  · have zz : leafCost P ζ S x = 0 := by rw [leafCost,z,mul_zero]
    rw [zz,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left h av).trans
      (mul_le_of_le_one_left bn ((div_le_one hp).mpr pa.le))
  have out (i : I) (hi : i ∈ S) : ν.p (x i) = 0 := by
    have d := low_matched bp x z i hi
    exact (ν.nn _).eq_or_lt.resolve_right (fun k => (vs _ k).2 d) |>.symm
  have h' : leafCost P μ S x ≤ (1-S.card*θ) * leafPrior β S x :=
    mandatory_discount hp n t g base x out
  refine (add_le_add (mul_le_mul_of_nonneg_left h' av) l).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_of_le_one_left bn (r _ hk)

theorem offer_pair (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (budget : StarBudget J.card P W) (an : 0 ≤ a) (al : a ≤ 1)
    (bl : β.mass F < P) (cp : P < β.mass H)
    (e : a*β.mass H+(1-a)*β.mass F = P) : Offers β F H J P W a := by
  exact offer_pair_for hd hp pl
    (row_budget_of_star hp pl budget an (Law.mass_nonneg _ _) bl (Law.mass_one _ _) e)
    an al bl cp e

end FormalResearch.Discrete.Paths.Fan
