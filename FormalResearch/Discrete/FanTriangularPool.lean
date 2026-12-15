import FormalResearch.Discrete.FanSwitchScale

/-!
# Pooling the two ordinary rows at a smaller degree

A unit price follows from two rows alone, ignoring all the
exceptional rows. The high row need only have enough mass.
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


theorem pool_two_rows {σ : Law (I → V)}
    (hd : 2 ≤ J.card) (hp : 0 < P) (qn : 0 < q) (ql : q ≤ 1) (b : β.mass F = P*q)
    (v : BaseCredit β J F P σ) (hs : S ⊆ J) (x : I → V) :
    unitTop J.card P q * leafCost P σ S x +
      P*q^J.card * leafCost P (iid I (restrictLaw β F)) S x ≤ P * leafPrior β S x := by
  have j := leaf_nonneg β S x
  have an : 0 ≤ unitTop J.card P q :=
    mul_nonneg hp.le (sub_nonneg.mpr (pow_le_one₀ qn.le ql))
  by_cases f : acceptsPin F S x
  · have m := v S hs x
    rw [permits,if_pos f,mul_one] at m
    have m' := mul_le_mul_of_nonneg_left m an
    have h := power_interpolate hd (card_le_card hs) qn.le ql
    obtain ⟨o,_⟩ := common_low_charge hp qn ql b hs x
    unfold unitTop at *
    linarith only [m',o,mul_le_mul_of_nonneg_right h (mul_nonneg hp.le j)]
  have n : 0 < β.mass F := b.symm ▸ mul_pos hp qn
  have w : (iid I (restrictLaw β F)).mass (onSet S x) = 0 :=
    by_contra (fun t => f (low_matched n x t))
  have o : leafCost P (iid I (restrictLaw β F)) S x = 0 := by rw [leafCost,w,mul_zero]
  rw [o,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_left (credit_cap v hs x) an).trans
    (mul_le_mul_of_nonneg_right (show unitTop J.card P q ≤ P from
      mul_le_of_le_one_right hp.le (sub_le_self _ (pow_nonneg qn.le _))) j)
end FormalResearch.Discrete.Paths.Fan
