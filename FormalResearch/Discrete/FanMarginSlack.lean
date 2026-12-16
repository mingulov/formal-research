import FormalResearch.Discrete.FanMarginEscape

/-!
# Reserving two exceptional row masses

For a common pin of length below the full length, the remaining
budget is at least the endpoint slack divided by the degree.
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


def MarginSpare (d : ℕ) (P q a τ : ℝ) :=
  2*τ*d ≤ P-(a+P*q^d)

theorem margin_spare (hd : 2 ≤ d) (hp : 0 < P) (r : Room d P q a)
    (tn : 0 < τ) (h : MarginSpare d P q a τ) :
    a + 2*τ ≤ P ∧ ∀ k : ℕ, k < d → a*(1-(k:ℝ)/d)+P*q^(d-k)+2*τ ≤ P := by
  obtain ⟨n,l,_,_,_,j⟩ := r
  have t : (2:ℝ) ≤ d := by exact_mod_cast hd
  have f : (0:ℝ) < d := by linarith
  unfold MarginSpare at h
  constructor
  · linarith only [h,mul_nonneg hp.le (pow_nonneg n.le d),
      mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ d by linarith) tn.le]
  intro k hk
  have e : (1:ℝ)/d ≤ 1 - (k:ℝ)/d := by
    have z : (k:ℝ)+1 ≤ d := by exact_mod_cast hk
    rw [le_sub_iff_add_le,← add_div,div_le_one f]
    linarith
  have a₀ := mul_le_mul_of_nonneg_left (power_interpolate hd hk.le n.le l.le) hp.le
  have b : 2*τ ≤ (1-(k:ℝ)/d)*(P-(a+P*q^d)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr j.le))
    rwa [one_div,inv_mul_eq_div,le_div_iff₀ f]
  linarith only [a₀,b]

def BaseCredit (β : Law V) (J : Finset I) (F : V → Prop) (P : ℝ) (ν : Law (I → V)) :=
  ∀ S ⊆ J, ∀ x, leafCost P ν S x ≤ leafPrior β S x *
    (1 - (S.card:ℝ)/J.card * permits F S x)

theorem common_credit (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (r : Room J.card P q a) (b : β.mass F = P*q) :
    ∃ ν, BaseCredit β J F P ν := by
  have l : β.mass F < P := b.trans_lt (mul_lt_of_lt_one_right hp r.2.1)
  have e : β.mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
  obtain ⟨ν,_,t⟩ := credit_row hd hp pl l (pl.le.trans_eq e.symm)
  refine ⟨ν,fun S h x => ?_⟩
  have z := t S h x
  rwa [e,full_redraw hp pl r,mul_one] at z

theorem credit_cap {σ : Law (I → V)} (v : BaseCredit β J F P σ)
    (h : S ⊆ J) (x : I → V) : leafCost P σ S x ≤ leafPrior β S x :=
  (v S h x).trans (mul_le_of_le_one_right (leaf_nonneg _ _ _)
    (sub_le_self _ (mul_nonneg (by positivity) (by unfold permits; split <;> simp))))
end FormalResearch.Discrete.Paths.Fan
