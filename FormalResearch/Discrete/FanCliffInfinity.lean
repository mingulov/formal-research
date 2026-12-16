import FormalResearch.Discrete.FanCliffCusp

/-!
# The superlogarithmic endpoint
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

theorem cliff_infinity (l : Tendsto bs atTop atTop)
    (n : 2 ≤ a) (o : Bool)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop atTop) :
    Tendsto (fun i => log (cliffValue a (bs i) (ds i) o)/log (bs i))
      atTop (𝓝 (a:ℝ)) := by
  let m : ℕ := 2^a-1
  have s : 4 ≤ 2^a := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) n)
  have m' : 3 ≤ m := by unfold m;omega
  have ap : 0 < a := by omega
  have mp : 0 < m := by omega
  have w : Tendsto (fun i => (ds i:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (cliff_log l)
    filter_upwards [l.eventually_ge_atTop 2,v.eventually_ge_atTop 1] with i b t
    have j : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
    exact (one_le_div (log_pos j)).mp t
  have h := cliff_sizes a l w
  apply tendsto_order.mpr
  constructor
  · intro x j
    let L := fun i => cuspLevel a (bs i) m
    have z : Tendsto (fun i => log (L i)/log (bs i)) atTop (𝓝 1) :=
      cliff_scaled l (by positivity : 0 < 2*(m:ℝ)^2*a)
    have q := (z.const_mul (a:ℝ)).sub ((cliff_log l).const_div_atTop (log (3*(m:ℝ)+2)))
    rw [mul_one,sub_zero] at q
    have t : Tendsto (fun i => log ((L i)^a/(3*m+2))/log (bs i)) atTop (𝓝 (a:ℝ)) := by
      refine q.congr' ?_
      filter_upwards [h] with i b
      have p := zero_lt_one.trans_le (cusp_level m' n b.1 (show L i=_ from rfl)).1
      rw [log_div (by positivity) (by positivity),log_pow,sub_div,mul_div_assoc]
    refine cliff_under l t ?_ j
    filter_upwards [h,v.eventually_ge_atTop ((2*(m:ℝ)+3)*a)] with i b y
    have p := zero_lt_one.trans_le (cusp_level m' n b.1 (show L i=_ from rfl)).1
    have r : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
    exact ⟨by positivity,cliff_terminal n b.1 b.2 o rfl rfl ((le_div_iff₀ (log_pos r)).mp y)⟩
  intro x j
  let K := max 1 (cuspConstant a m)
  have k : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine cliff_over l (cliff_ceiling a l k) ?_ j
  filter_upwards [h] with i q
  exact ⟨cliff_positive n q.1 q.2 o,cliff_saturated n q.1 q.2 o⟩

end FormalResearch.Discrete.Paths.Fan
