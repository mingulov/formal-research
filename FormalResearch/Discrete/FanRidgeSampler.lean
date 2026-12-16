import FormalResearch.Discrete.FanRidgePay

/-!
# An upper envelope retaining the copy count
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

theorem ridge_sampler (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (h : ridgeEdge R (p 1) (p 0) ((1/2)^U.card) P Q τ α)
    (g : 0 < P) (s : P ≤ Q) (q : Q ≤ (1/2)^U.card)
    (l : 1 ≤ L) (o : 0 < τ) (j : τ ≤ 1/32)
    (n : 1 ≤ x) (k : 1 ≤ t) (a : 1/2 ≤ x*α)
    (b : (1/2)^W.card ≤ t*(α*τ)) (c : 1/2 ≤ t*L*(α*τ))
    (f : 4*W.card*τ ≤ 1+log L) :
    Spread A p R (ridgeBill U.card x t*ridgeRate ((1/2)^U.card) P Q L J.card) := by
  have tp := zero_lt_one.trans_le k
  have xp := zero_lt_one.trans_le n
  have lp := zero_lt_one.trans_le l
  have qp := g.trans_le s
  have u : x^U.card*exp 1*t ≤ ridgeBill U.card x t := le_max_left _ _
  have z : 0 ≤ ridgeBill U.card x t := le_trans (by positivity) u
  have d : L ≤ ridgeRate ((1/2)^U.card) P Q L J.card :=
    le_trans (le_mul_of_one_le_right lp.le (one_le_pow₀ ((one_le_div qp).mpr q)))
      (le_max_right _ _)
  rcases h with ⟨w,y,i,p',q',B⟩|⟨Y,X,y,P',Q',r',⟨h,a'⟩,t'⟩
  · have A := a.trans (mul_le_mul_of_nonneg_left p' xp.le)
    have H := b.trans (mul_le_mul_of_nonneg_left q' tp.le)
    rcases B with ⟨r',v⟩|⟨r',v⟩
    · obtain ⟨m,j'⟩ := cusp_exp (a:=1) o (by linarith only [j]) l (by simpa using f) v
      rw [Nat.cast_one,pow_one] at j'
      refine spread_enlarge (cusp_charge r e i r' n (spread_exp (by positivity)) k A m H)
        (le_trans ?_ (mul_le_mul u d lp.le z))
      linarith only [mul_le_mul_of_nonneg_left j' (by positivity : 0 ≤ x^U.card*t)]
    refine spread_enlarge (ridge_high_pay r e i A v r' g (s.trans q) n k H)
      (mul_le_mul ?_ (le_max_left _ _) (by positivity) z)
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (spread_exp (by norm_num : (0:ℝ) ≤ 1))) tp.le).trans u
  refine spread_enlarge (ridge_pair_pay r e P' Q' r' a'
    (c.trans (mul_le_mul_of_nonneg_left t' (by positivity)))
    qp q l k (b.trans (mul_le_mul_of_nonneg_left h tp.le))) ?_
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) z

end FormalResearch.Discrete.Paths.Fan
