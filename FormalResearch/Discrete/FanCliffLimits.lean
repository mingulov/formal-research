import FormalResearch.Discrete.FanCliffRates

/-!
# Exponents of the mixed-price upper and lower estimates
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

theorem cliff_rate (l : Tendsto bs atTop atTop)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c))
    (up : 0 < u) (pp : 0 < P) (qp : 0 < Q) (kp : 0 < K) :
    Tendsto (fun i => log (K*ridgeRate u P Q (gaugeIndex (bs i)) (ds i))/log (bs i))
      atTop (𝓝 (max (c*log (u/P)) (1+c*log (u/Q)))) := by
  obtain ⟨x,y⟩ := cliff_prices l v up pp qp
  have t := ((cliff_log l).const_div_atTop (log K)).add (x.max y)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [l.eventually_ge_atTop 2] with i b
  have j : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  have n := zero_lt_one.trans_le (gauge_index j.le).1
  rw [ridgeRate,log_mul kp.ne' (by positivity),add_div,
    cliff_log_max (by positivity) (by positivity) (log_pos j)]

theorem cliff_floor (a : ℕ) (l : Tendsto bs atTop atTop)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c))
    (up : 0 < u) (pp : 0 < P) (qp : 0 < Q) (kp : 0 < K) :
    Tendsto (fun i => log (ridgeFloor u P Q (gaugeIndex (bs i)) a (ds i)/K)/log (bs i))
      atTop (𝓝 (min (a:ℝ) (min (c*log (u/P)) (1+c*log (u/Q))))) := by
  obtain ⟨x,y⟩ := cliff_prices l v up pp qp
  have w := (cliff_index (show Tendsto (fun i => (bs i:ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop.comp l)).const_mul (a:ℝ)
  have t := (w.min (x.min y)).sub ((cliff_log l).const_div_atTop (log K))
  rw [mul_one,sub_zero] at t
  refine t.congr' ?_
  filter_upwards [l.eventually_ge_atTop 2] with i b
  have j : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  have n := zero_lt_one.trans_le (gauge_index j.le).1
  rw [ridgeFloor,log_div (by positivity) kp.ne',sub_div,
    cliff_log_min (by positivity) (by positivity) (log_pos j),
    ← mul_div_assoc,← log_pow,
    cliff_log_min (by positivity) (by positivity) (log_pos j)]

end FormalResearch.Discrete.Paths.Fan
