import FormalResearch.Discrete.FanCliffAbove

/-!
# The divergent sublogarithmic endpoint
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

/-- The lower endpoint requires divergent copy count: fixed copy
count has a different exponent. -/
theorem cliff_zero (l : Tendsto bs atTop atTop)
    (n : 2 ≤ a) (o : Bool)
    (w : Tendsto (fun i => (ds i:ℝ)) atTop atTop)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 0)) :
    Tendsto (fun i => log (cliffValue a (bs i) (ds i) o)/log (bs i))
      atTop (𝓝 1) := by
  have h := cliff_sizes a l w
  apply tendsto_order.mpr
  constructor
  · intro x j
    refine cliff_under l (cliff_baseline a l w) ?_ j
    filter_upwards [h] with i k
    refine ⟨?_,cliff_ternary n k.1 k.2 o⟩
    have g := zero_lt_one.trans_le
      (gauge_index (show 1 ≤ gaugeLoad a (bs i) from le_max_left _ _)).1
    unfold gaugeFactor
    positivity
  intro x j
  let m : ℕ := 2^a-1
  let u : ℝ := (1/2)^a
  have d : m+1=2^a := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  have p : 0 < u := by unfold u;positivity
  have g : u/4 < u := by linarith only [p]
  have q : 2*(u/4)+m*u < 1 := by
    have t : u*(m+1)=1 := cusp_power a d
    linarith only [t,p]
  let K := max 1 (ridgeConstant a (ridgeSlack m (u/4) u))
  have kp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have pp : 0 < u/4 := by positivity
  have e := cliff_rate l v p pp p kp
  norm_num at e
  refine cliff_over l e ?_ j
  filter_upwards [h] with i k
  exact ⟨cliff_positive n k.1 k.2 o,cliff_above n k.1 k.2 o d pp g le_rfl q⟩

end FormalResearch.Discrete.Paths.Fan
