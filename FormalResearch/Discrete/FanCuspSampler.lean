import FormalResearch.Discrete.FanCuspCharge

/-!
# Competing with arbitrary dependence by product sampling
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

theorem cusp_sampler (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (h : cuspEdge R (p 1) (p 0) M ((1/2)^U.card) τ η ρ)
    (o : 0 < τ) (c : τ ≤ 1/4) (l : 1 ≤ L)
    (m : 1 ≤ D) (n : 1 ≤ t)
    (a : 1/2 ≤ D*(1/(4*M))) (b : 1/2 ≤ (D*L)*η)
    (k : (1/2)^W.card ≤ t*ρ)
    (g : 4*W.card*τ ≤ U.card*(1+log L)) :
    Spread A p R ((D^U.card*exp U.card*t)*L^U.card) := by
  obtain ⟨x,y,f,i,j',h⟩ := h
  have dp := zero_lt_one.trans_le m
  have tp := zero_lt_one.trans_le n
  have lp := zero_lt_one.trans_le l
  have w := k.trans (mul_le_mul_of_nonneg_left j' tp.le)
  rcases h with ⟨a',b'⟩|⟨a',b'⟩
  · obtain ⟨v,s⟩ := cusp_exp o c l g b'
    refine spread_enlarge (cusp_charge r e f i m (spread_exp (by positivity)) n
      (a.trans (mul_le_mul_of_nonneg_left a' dp.le)) v w) ?_
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s
      (by positivity : 0 ≤ D^U.card)) tp.le
    linarith only [u]
  have p' := one_le_mul_of_one_le_of_one_le m l
  refine spread_enlarge (cusp_charge r e f i p' (le_refl 1) n
    (b.trans (mul_le_mul_of_nonneg_left a' (by positivity))) (by rwa [one_mul]) w) ?_
  rw [one_pow,mul_one,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right
    (spread_exp (by positivity : 0 ≤ (U.card:ℝ))) (by positivity : 0 ≤ D^U.card*t*L^U.card)]

end FormalResearch.Discrete.Paths.Fan
