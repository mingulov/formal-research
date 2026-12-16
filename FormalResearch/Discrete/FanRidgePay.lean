import FormalResearch.Discrete.FanRidgeEdge

/-!
# Separate prices for high and crossing supports
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

def ridgeRate (u P Q L : ℝ) (d : ℕ) := max ((u/P)^d) (L*(u/Q)^d)
def ridgeBill (a : ℕ) (x t : ℝ) :=
  max (x^a*exp 1*t) (2^a*t*t)

theorem ridge_high_pay (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (i : R (sides w y)) (a : 1/2 ≤ x*(p 1).p w) (l : 1/2 ≤ brushCol R (p 1) y)
    (j : P ≤ brushRow R (p 0) w) (o : 0 < P) (h : P ≤ (1/2)^U.card)
    (n : 1 ≤ x) (b : 1 ≤ t) (f : (1/2)^W.card ≤ t*(p 0).p y) :
    Spread A p R (x^U.card*t*(((1/2)^U.card/P)^J.card)) := by
  have d : 1 ≤ (1/2)^U.card/P := (one_le_div o).mpr h
  have c : (1/2)^U.card ≤ ((1/2)^U.card/P)*brushRow R (p 0) w :=
    le_trans (div_mul_cancel₀ _ o.ne').ge
      (mul_le_mul_of_nonneg_left j (zero_le_one.trans d))
  have g := game_point r (by norm_num) e i n (le_refl 1) d b a (by rwa [one_mul]) c f
  rw [one_pow,one_mul,← mul_assoc,← pow_succ,
    Nat.sub_add_cancel (card_pos.mpr (show U.Nonempty from ⟨_,(cluster_shared r).1⟩))] at g
  rw [mul_comm _ t,← mul_assoc] at g
  exact g

theorem ridge_pair_pay (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (f : Q ≤ (p 0).mass Y) (g : 1/4 ≤ (p 1).mass X)
    (h : ∀ w, X w → permitFibre R Y w) (a : 1/2 ≤ brushCol R (p 1) y)
    (l : 1/2 ≤ t*L*(p 1).mass (fun w => X w ∧ R (sides w y)))
    (o : 0 < Q) (b : Q ≤ (1/2)^U.card)
    (n : 1 ≤ L) (k : 1 ≤ t) (d : (1/2)^W.card ≤ t*(p 0).p y) :
    Spread A p R ((2^U.card*t*t)*(L*((1/2)^U.card/Q)^J.card)) := by
  have j : 1 ≤ (1/2)^U.card/Q := (one_le_div o).mpr b
  have c : (1/2)^U.card ≤ ((1/2)^U.card/Q)*(p 0).mass Y :=
    le_trans (div_mul_cancel₀ _ o.ne').ge
      (mul_le_mul_of_nonneg_left f (zero_le_one.trans j))
  rw [← Law.mass_single] at d
  have s := spread_rectangle r (by norm_num) e (by norm_num : (1:ℝ) ≤ 2)
    (le_refl 1) (one_le_mul_of_one_le_of_one_le k n) j k
    (X:=X) (Z:=fun w => R (sides w y)) (Y:=Y) (H:=fun w => w=y)
    (S':=fun w => X w ∧ R (sides w y))
    (by linarith only [g]) (by rw [one_mul];exact a) l c d
    (fun _ w => w) (fun x z _ _ v w => h x v z w) (fun _ _ _ _ w d => d.symm ▸ w)
  refine spread_enlarge s ?_
  rw [one_pow,mul_one]
  exact le_of_eq (by ring)

end FormalResearch.Discrete.Paths.Fan
