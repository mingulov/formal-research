import FormalResearch.Discrete.FanSwitchAllSizes

/-!
# Explicit cap ratios for arbitrary repeated tests

The price is a genuine minimum on the instances considered.
All copy counts are controlled by one logarithmic difference.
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

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


def pointPrice (A : Pattern r I E) (w : Fin r → Law V) (G : (Fin r → V) → Prop) :=
  sInf {c | Atomic A w G c}

theorem pointPrice_eq (h : ∀ c, Atomic A w G c ↔ W ≤ c) : pointPrice A w G = W :=
  IsLeast.csInf_eq (show IsLeast {c | Atomic A w G c} W from
    ⟨(h W).mpr le_rfl,fun c v => (h c).mp v⟩)

theorem star_point_price (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : ℕ) :
    pointPrice (starCopies t d) p R = exp ((t:ℝ)*logTariff d p R) :=
  pointPrice_eq ((star_copy_value hd hp pl e).2.2 t)

theorem star_price_ratio (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (e' : Paths.density p R' = P) (t : ℕ) :
    pointPrice (starCopies t d) p R / pointPrice (starCopies t d) p R' =
      exp ((t:ℝ)*(logTariff d p R - logTariff d p R')) := by
  rw [star_point_price hd hp pl e,star_point_price hd hp pl e',mul_sub,exp_sub]

theorem switch_upper [Nonempty V] (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) (s : SwitchBudget k R R') (t : ℕ) :
    let p := uniformPair V
    pointPrice (starCopies t d) p R / pointPrice (starCopies t d) p R' ≤
      exp (2 * editRate d P * t * k / (Fintype.card V:ℝ)^2) := by
  intro p
  have v := le_trans (le_abs_self _) (multiple_switch_upper hd hp pl e s)
  rw [star_price_ratio hd hp pl e (s.margins.2.2.symm.trans e),exp_le_exp]
  exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg t)).trans_eq (by ring)
end FormalResearch.Discrete.Paths.Fan
