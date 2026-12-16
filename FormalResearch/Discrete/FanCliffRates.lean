import FormalResearch.Discrete.FanCliffBaseline

/-!
# The separate logarithmic prices of the two copy routes
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t τ σ ρ ε s x y z c : ℝ} {o : Bool}
variable {bs ds : ℕ → ℕ} {X Y : ℕ → ℝ}

theorem cliff_prices (l : Tendsto bs atTop atTop)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c))
    (up : 0 < u) (_pp : 0 < P) (qp : 0 < Q) :
    Tendsto (fun i => log ((u/P)^ds i)/log (bs i)) atTop (𝓝 (c*log (u/P))) ∧
    Tendsto (fun i => log (gaugeIndex (bs i)*(u/Q)^ds i)/log (bs i))
      atTop (𝓝 (1+c*log (u/Q))) := by
  constructor
  · refine (v.mul_const (log (u/P))).congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [log_pow,div_mul_eq_mul_div]
  have t := cliff_index (show Tendsto (fun i => (bs i:ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop.comp l)
  refine (t.add (v.mul_const (log (u/Q)))).congr' ?_
  filter_upwards [l.eventually_ge_atTop 1] with i b
  have n := zero_lt_one.trans_le (gauge_index (show (1:ℝ) ≤ bs i by exact_mod_cast b)).1
  rw [log_mul n.ne' (by positivity),log_pow,add_div,div_mul_eq_mul_div]

theorem cliff_log_max (p : 0 < x) (q : 0 < y) (h : 0 < z) :
    max (log x/z) (log y/z) = log (max x y)/z := by
  rcases le_total x y with a|a
  · rw [max_eq_right a,max_eq_right (div_le_div_of_nonneg_right (log_le_log p a) h.le)]
  rw [max_eq_left a,max_eq_left (div_le_div_of_nonneg_right (log_le_log q a) h.le)]

theorem cliff_log_min (p : 0 < x) (q : 0 < y) (h : 0 < z) :
    min (log x/z) (log y/z) = log (min x y)/z := by
  rcases le_total x y with a|a
  · rw [min_eq_left a,min_eq_left (div_le_div_of_nonneg_right (log_le_log p a) h.le)]
  rw [min_eq_right a,min_eq_right (div_le_div_of_nonneg_right (log_le_log q a) h.le)]

end FormalResearch.Discrete.Paths.Fan
