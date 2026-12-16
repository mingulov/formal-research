import FormalResearch.Discrete.FanSpreadRectangle

/-!
# A convenient logarithmic price for rectangular restrictions
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {X Z S' Y H : V → Prop} {x w z y t : ℝ}

theorem spread_exp (h : 0 ≤ x) : 1 ≤ exp x := by linarith only [add_one_le_exp x,h]

theorem spread_exp_cost {v : ℝ} (n : 0 ≤ v) (u : P ≤ (1+x)*v) :
    P ≤ exp x*v :=
  u.trans (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp x]) n)

theorem spread_box (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (a : 0 ≤ x) (b : 0 ≤ w) (c : 0 ≤ z) (u : 0 ≤ y) (v : 0 ≤ t)
    (f : P ≤ (1+x)*(p 1).mass X) (g : P ≤ (1+w)*(p 1).mass Z)
    (m : P ≤ (1+z)*(p 1).mass S') (n : P^U.card ≤ (1+y)*(p 0).mass Y)
    (l : P^W.card ≤ (1+t)*(p 0).mass H)
    (shared : ∀ s, S' s → X s ∧ Z s)
    (left : ∀ s t, 0 < (p 1).p s → 0 < (p 0).p t → X s → Y t → R (sides s t))
    (right : ∀ s t, 0 < (p 1).p s → 0 < (p 0).p t → Z s → H t → R (sides s t))
    (fee : U.card*x + W.card*w + z + (J.card*y + t) ≤ K) :
    Spread A p R (exp K) := by
  refine spread_enlarge (spread_rectangle r hp e (spread_exp a) (spread_exp b)
    (spread_exp c) (spread_exp u) (spread_exp v) (spread_exp_cost (Law.mass_nonneg _ _) f)
    (spread_exp_cost (Law.mass_nonneg _ _) g) (spread_exp_cost (Law.mass_nonneg _ _) m)
    (spread_exp_cost (Law.mass_nonneg _ _) n) (spread_exp_cost (Law.mass_nonneg _ _) l)
    shared left right) ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add]
  exact exp_le_exp.mpr fee

theorem spread_flat (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (a : 0 ≤ x) (b : 0 ≤ y)
    (f : P ≤ (1+x)*(p 1).mass X) (g : P^U.card ≤ (1+y)*(p 0).mass Y)
    (valid : ∀ s t, 0 < (p 1).p s → 0 < (p 0).p t → X s → Y t → R (sides s t))
    (fee : ((U.card:ℝ)+W.card+1)*x + (J.card+1)*y ≤ K) :
    Spread A p R (exp K) := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  exact spread_box r hp e a a a b b f f f g
    ((pow_le_pow_of_le_one hp.le pl r.size).trans g)
    (fun _ h => ⟨h,h⟩) valid valid (by linarith only [fee])

theorem spread_column (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (a : 0 ≤ x) (b : 0 ≤ y) {v : V}
    (f : P ≤ (1+x)*brushCol R (p 1) v) (g : P^U.card ≤ (1+y)*(p 0).p v)
    (fee : ((U.card:ℝ)+W.card+1)*x + (J.card+1)*y ≤ K) :
    Spread A p R (exp K) := by
  rw [← Law.mass_single] at g
  refine spread_flat r hp e a b (X:=fun s => R (sides s v)) f g ?_ fee
  exact fun _ _ _ _ a h => h.symm ▸ a

end FormalResearch.Discrete.Paths.Fan
