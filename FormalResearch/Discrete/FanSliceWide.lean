import FormalResearch.Discrete.FanSliceWitness

/-!
# Continuous excess just outside the critical window

If the first permissible increment is at a fixed fraction x of
n² log n, with 0<x<1, the worst excess multiplied by n² tends
to 1/x. The lower bound uses adjustable column rectangles.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}

theorem slice_budget (hk : d < k) (z : sliceGrid d k e) : (k-d)*e ≤ k := by
  have s := z.1
  rw [Nat.mul_sub,Nat.mul_one] at s
  omega

theorem slice_log_upper (v : 1 < n) (hk : d < k) (z : sliceGrid d k e)
    (w : 1 ≤ B) (f : B^k ≤ n^(k-d)) :
    e*(B-1) ≤ log n * B := by
  have t := zero_lt_one.trans_le w
  have p := zero_lt_one.trans v
  have m := Real.log_le_log (pow_pos t _) f
  rw [log_pow,log_pow] at m
  have s : ((k-d:ℕ):ℝ)*e ≤ k := by exact_mod_cast slice_budget hk z
  have l : e*log B ≤ log n := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < k-d by omega) : (0:ℝ) < (k-d:ℕ))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right s (Real.log_nonneg w)).trans m
  have a := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos t) (Nat.cast_nonneg e)
  have r := mul_le_mul_of_nonneg_right (a.trans l) t.le
  rw [mul_assoc,sub_mul,one_mul,inv_mul_cancel₀ t.ne'] at r
  exact r

theorem slice_scaled_upper (v : 1 < n) (hk : d < k) (z : sliceGrid d k e)
    (w : 1 ≤ B) (f : B^k ≤ n^(k-d))
    (a : 0 < e/(n^2*log n) - 1/n^2) :
    n^2*(B-1) ≤ 1/(e/(n^2*log n) - 1/n^2) := by
  have t := zero_lt_one.trans v
  have l := log_pos v
  have m := slice_log_upper v hk z w f
  rw [le_div_iff₀ a]
  field_simp
  linarith only [m]

theorem slice_wide {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    {D K E : ℕ → ℕ} (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/((Fintype.card (V i):ℝ)^2 * log (Fintype.card (V i))))
      atTop (𝓝 x)) (p : 0 < x) (r : x < 1) :
    Tendsto (fun i => (Fintype.card (V i):ℝ)^2 *
      (conePeak (V i) (D i) (K i) - 1)) atTop (𝓝 (1/x)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y h
    rcases le_or_gt y 0 with a|a
    · obtain ⟨b,z,g⟩ := exists_between r
      exact slice_test_limit l t u p z g (a.trans_lt (one_div_pos.mpr (p.trans z)))
    have c : x < 1/y := by
      rw [lt_div_iff₀ a,mul_comm]
      exact (lt_div_iff₀ p).mp h
    obtain ⟨b,z,g⟩ := exists_between (lt_min r c)
    apply slice_test_limit l t u p z (lt_min_iff.mp g).1
    rw [lt_div_iff₀ (p.trans z),mul_comm]
    exact (lt_div_iff₀ a).mp (lt_min_iff.mp g).2
  intro y h
  have j := u.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l))
  rw [sub_zero] at j
  have f := (tendsto_const_nhds (x:=(1:ℝ))).div j p.ne'
  filter_upwards [t,(tendsto_order.mp j).1 _ p,f.eventually_lt_const h] with i w a b
  obtain ⟨s,_,g⟩ := cone_finite (V i) w.1 w.2.1
  have v : 1 < (Fintype.card (V i):ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V i))
  exact (slice_scaled_upper v w.2.1 w.2.2.1 ((le_max_left _ _).trans s) g a).trans_lt b

end FormalResearch.Discrete.Paths.Fan
