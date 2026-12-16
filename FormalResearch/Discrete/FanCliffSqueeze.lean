import FormalResearch.Discrete.FanCliffChoice

/-!
# Passing bounds through the normalized logarithm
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

theorem cliff_under (l : Tendsto bs atTop atTop)
    (v : Tendsto (fun i => log (X i)/log (bs i)) atTop (𝓝 y))
    (j : ∀ᶠ i in atTop, 0 < X i ∧ X i ≤ Y i) (p : x < y) :
    ∀ᶠ i in atTop, x < log (Y i)/log (bs i) := by
  filter_upwards [l.eventually_ge_atTop 2,(tendsto_order.mp v).1 _ p,j] with i n h k
  have b : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  exact h.trans_le (div_le_div_of_nonneg_right (log_le_log k.1 k.2) (log_pos b).le)

theorem cliff_over (l : Tendsto bs atTop atTop)
    (v : Tendsto (fun i => log (Y i)/log (bs i)) atTop (𝓝 y))
    (j : ∀ᶠ i in atTop, 0 < X i ∧ X i ≤ Y i) (p : y < x) :
    ∀ᶠ i in atTop, log (X i)/log (bs i) < x := by
  filter_upwards [l.eventually_ge_atTop 2,(tendsto_order.mp v).2 _ p,j] with i n h k
  have b : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_right (log_le_log k.1 k.2) (log_pos b).le) h

theorem cliff_sizes (a : ℕ) (l : Tendsto bs atTop atTop)
    (w : Tendsto (fun i => (ds i:ℝ)) atTop atTop) :
    ∀ᶠ i in atTop, a ≤ bs i ∧ 1 ≤ ds i := by
  filter_upwards [l.eventually_ge_atTop a,w.eventually_ge_atTop 1] with i h k
  exact ⟨h,by exact_mod_cast k⟩

end FormalResearch.Discrete.Paths.Fan
