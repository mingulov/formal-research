import FormalResearch.Discrete.FanGaugeBudget

/-!
# Pay for just one common earlier coordinate
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

variable {v y' : V}

/-- Pin the frequent column v on every short copy. A different
column y' pays for the long hub, leaving only the cost of obtaining
a compatible earlier letter on the one common site. -/
theorem gauge_cross (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (c : 1 ≤ C) (k : 1 ≤ K)
    (q : (1/2)^U.card ≤ (p 0).p v) (g : δ = 1/2-brushCol R (p 1) v)
    (n : 0 ≤ δ) (l : δ ≤ 3/8) (u : 2*δ ≤ K*(1/2)^U.card)
    (h : 1/2 ≤ brushCol R (p 1) y')
    (b : (1/2)^W.card ≤ 16*K*(p 0).p y')
    (f : 1/2 ≤ 256*K*C*(p 1).mass (fun z => R (sides z v) ∧ R (sides z y'))) :
    Spread A p R (gaugeBudget K C) := by
  have a : (1/2:ℝ) ≤ exp (8*δ)*brushCol R (p 1) v := by
    apply spread_exp_cost (by linarith only [g,l])
    nlinarith only [g,n,l]
  have kz : 0 < K := zero_lt_one.trans_le k
  have cp := zero_lt_one.trans_le c
  have bill : 1 ≤ 256*K*C := one_le_mul_of_one_le_of_one_le (by linarith only [k]) c
  rw [← Law.mass_single] at q b
  have t := spread_rectangle r (by norm_num) e (spread_exp (by positivity))
    (le_refl 1) bill (le_refl 1) (by linarith only [k] : 1 ≤ 16*K)
    (X:=fun z => R (sides z v)) (Z:=fun z => R (sides z y'))
    (Y:=fun z => z=v) a (by rw [one_mul];exact h) f (by rw [one_mul];exact q) b
    (fun _ w => w) (fun _ _ _ _ w d => d.symm ▸ w) (fun _ _ _ _ w d => d.symm ▸ w)
  apply spread_enlarge t
  simp only [one_pow,one_mul,mul_one,← exp_nat_mul,gaugeBudget]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg U.card),
    mul_le_mul_of_nonneg_left (gauge_half U.card) kz.le]

end FormalResearch.Discrete.Paths.Fan
