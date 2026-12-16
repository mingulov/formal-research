import FormalResearch.Discrete.FanSlateWindow

/-!
# The exact sparse order, including fixed copy count
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}
variable {bs ds : ℕ → ℕ} {c : ℝ}

theorem slate_eventual (v : 2 ≤ a) (l : Tendsto bs atTop atTop)
    (k : c*log (4*rimK (2^a+1)) < 1)
    (t : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c))
    (w : ∀ᶠ i in atTop, 1 ≤ ds i) (o : Bool) :
    ∀ᶠ i in atTop, gaugeFactor a (bs i) (ds i)/16 ≤ cliffValue a (bs i) (ds i) o ∧
      cliffValue a (bs i) (ds i) o ≤ slateConstant a (2^a+1)*gaugeFactor a (bs i) (ds i) := by
  filter_upwards [slate_window a l k t,l.eventually_ge_atTop a,w] with i h j p
  exact slate_exact v j p h o

theorem slate_power (v : 2 ≤ a) (l : Tendsto bs atTop atTop)
    (k : c*log (4*rimK (2^a+1)) < 1)
    (t : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c))
    (w : ∀ᶠ i in atTop, 1 ≤ ds i) (o : Bool)
    (d : Tendsto (fun i => (ds i:ℝ)/(ds i+1)) atTop (𝓝 x)) :
    Tendsto (fun i => log (cliffValue a (bs i) (ds i) o)/log (bs i)) atTop (𝓝 x) := by
  let F := fun i => gaugeFactor a (bs i) (ds i)
  let K := max 1 (slateConstant a (2^a+1))
  have kp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have h := slate_eventual v l k t w o
  have u (i) := zero_lt_one.trans_le
    (gauge_index (show 1 ≤ gaugeLoad a (bs i) from le_max_left _ _)).1
  have p (i) : 0 < F i := rpow_pos_of_pos (u i) _
  have y : Tendsto (fun i => log (F i)/log (bs i)) atTop (𝓝 x) := by
    have z := d.mul (slate_index a l)
    rw [mul_one] at z
    refine z.congr' ?_
    filter_upwards with i
    rw [← mul_div_assoc,← log_rpow (u i)]
    rfl
  apply tendsto_order.mpr
  constructor
  · intro j b
    have z := y.sub ((cliff_log l).const_div_atTop (log 16))
    rw [sub_zero] at z
    have z' : Tendsto (fun i => log (F i/16)/log (bs i)) atTop (𝓝 x) := by
      refine z.congr' ?_
      filter_upwards with i
      rw [log_div (p i).ne' (by norm_num),sub_div]
    refine cliff_under l z' ?_ b
    filter_upwards [h] with i f
    exact ⟨div_pos (p i) (by norm_num),f.1⟩
  intro j b
  have z := ((cliff_log l).const_div_atTop (log K)).add y
  rw [zero_add] at z
  have z' : Tendsto (fun i => log (K*F i)/log (bs i)) atTop (𝓝 x) := by
    refine z.congr' ?_
    filter_upwards with i
    rw [log_mul kp.ne' (p i).ne',add_div]
  refine cliff_over l z' ?_ b
  filter_upwards [h] with i f
  exact ⟨(div_pos (p i) (by norm_num : (0:ℝ)<16)).trans_le f.1,
    f.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (p i).le)⟩

theorem slate_fixed (v : 2 ≤ a) (l : Tendsto bs atTop atTop)
    (k : 1 ≤ d) (o : Bool) :
    Tendsto (fun i => log (cliffValue a (bs i) d o)/log (bs i))
      atTop (𝓝 ((d:ℝ)/(d+1))) := by
  exact slate_power (ds:=fun _ => d) (c:=0) v l (by simp)
    ((cliff_log l).const_div_atTop d) (Eventually.of_forall fun _ => k) o tendsto_const_nhds

end FormalResearch.Discrete.Paths.Fan
