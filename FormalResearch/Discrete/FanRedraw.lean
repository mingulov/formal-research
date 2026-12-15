import FormalResearch.Discrete.FanPremiumPlan

/-!
# Redraw as a credit on overlapping cylinders

The redraw is guaranteed not to reproduce any entry accepted by
the designated low row. Equality at the break point needs no redraw.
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


def GoodRow (J : Finset I) (F : V → Prop) (u : Law (I → V)) :=
  ∀ x, 0 < u.p x → ∀ i ∈ J, F (x i)

def acceptsPin (F : V → Prop) (S : Finset I) (x : I → V) :=
  ∀ i ∈ S, F (x i)

theorem direct_row (hp : 0 < P) (cp : P ≤ β.mass H) (J : Finset I) :
    GoodRow J H (iid I (restrictLaw β H)) ∧ ∀ S : Finset I, ∀ x,
      leafCost P (iid I (restrictLaw β H)) S x ≤ leafPrior β S x := by
  have c := hp.trans_le cp
  exact ⟨fun _ hx i _ => ((restrict_pos c _).mp (block_support hx i)).2,
    fun S x => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le cp _)
      (Law.mass_nonneg _ _)).trans (leaf_restricted_cost c S x)⟩

theorem credit_row (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (bl : β.mass F < P) (cp : P ≤ β.mass H) :
    ∃ u : Law (I → V), GoodRow J H u ∧ ∀ S ⊆ J, ∀ x,
      leafCost P u S x ≤ leafPrior β S x *
        (1 - (S.card:ℝ)/J.card * redrawRate J.card P (β.mass H) *
          (if acceptsPin F S x then 1 else 0)) := by
  rcases cp.eq_or_lt with e|c
  · obtain ⟨k,g⟩ := direct_row hp cp J
    refine ⟨_,k,fun S _ x => ?_⟩
    simpa [redrawRate,← e,div_self hp.ne'] using g S x
  have dp : (0:ℝ) < J.card := by positivity
  obtain ⟨rn,rl,rj⟩ := redraw_rate hp pl cp (Law.mass_one _ _) J.card
  let a := redrawRate J.card P (β.mass H)/J.card
  have n : 0 ≤ a := div_nonneg rn dp.le
  have t : J.card*a ≤ 1 := by unfold a; rwa [mul_div_cancel₀ _ dp.ne']
  have ab : a*β.mass F ≤ β.mass H-P := by
    refine (mul_le_mul_of_nonneg_left bl.le n).trans ?_
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ dp,mul_comm (β.mass H-P)]
    exact rj
  obtain ⟨γ,ν,gs,vs,base,step⟩ := high_letters hp c bl n ab
  refine ⟨mandatory J γ ν n t,?_,?_⟩
  · intro x hx i _
    rcases mandatory_support n t x hx i with g|g
    · exact gs _ g
    · exact (vs _ g).1
  intro S hs x
  split
  next v =>
    have out (i : I) (hi : i ∈ S) : ν.p (x i) = 0 :=
      ((ν.nn _).eq_or_lt.resolve_right fun k => (vs _ k).2 (v i hi)).symm
    rw [mul_one,div_mul_eq_mul_div,mul_div_assoc,mul_comm (leafPrior _ _ _)]
    exact mandatory_discount hp n t hs base x out
  next =>
    rw [mul_zero,sub_zero,mul_one]
    exact mandatory_cap hp n t hs base step x
end FormalResearch.Discrete.Paths.Fan
