import FormalResearch.Discrete.FanSlateExact

/-!
# Every sublogarithmic sequence enters the sparse regime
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

theorem slate_index (a : ℕ) (l : Tendsto bs atTop atTop) :
    Tendsto (fun i => log (gaugeIndex (gaugeLoad a (bs i)))/log (bs i)) atTop (𝓝 1) := by
  obtain ⟨p,n⟩ := cliff_load a l
  have t := (cliff_index p).mul n
  rw [mul_one] at t
  refine t.congr' ?_
  filter_upwards [p.eventually_gt_atTop 1] with i k
  rw [← mul_div_assoc,div_mul_cancel₀ _ (log_pos k).ne']

theorem slate_window (a : ℕ) (l : Tendsto bs atTop atTop)
    (k : c*log (4*rimK (2^a+1)) < 1)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c)) :
    ∀ᶠ i in atTop, slateSparse a (bs i) (ds i) := by
  let H := 4*rimK (2^a+1)
  have m : 2 ≤ 2^a+1 := Nat.add_le_add_right (one_le_pow₀ (by decide)) 1
  have p : 0 < H := by unfold H;linarith only [rim_k m]
  have t := (v.add ((cliff_log l).const_div_atTop 1)).mul_const (log H)
  rw [add_zero] at t
  obtain ⟨j,f,g⟩ := exists_between k
  filter_upwards [(tendsto_order.mp t).2 _ f,(tendsto_order.mp (slate_index a l)).1 _ g,
    l.eventually_ge_atTop 2] with i b r n
  have d : (1:ℝ) < bs i := by exact_mod_cast (show 1 < bs i by omega)
  have h := zero_lt_one.trans_le
    (gauge_index (show 1 ≤ gaugeLoad a (bs i) from le_max_left _ _)).1
  unfold slateSparse
  apply (log_le_log_iff (pow_pos p (ds i+1)) h).mp
  apply (div_le_div_iff_of_pos_right (log_pos d)).mp
  rw [log_pow,Nat.cast_add,Nat.cast_one,← div_mul_eq_mul_div,add_div]
  exact (b.trans r).le

end FormalResearch.Discrete.Paths.Fan
