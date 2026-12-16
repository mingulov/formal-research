import FormalResearch.Discrete.FanWideLarge

/-!
# A second estimate for bounded jumps

If the ratio is bounded the additive premium cannot simply be
ignored. Match the degree-root bound with a deliberately displaced
scalar trial, without assuming that either width or gap is fixed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {m θ : ℝ}

def gapShare (d k : ℕ) := ((k-d:ℕ):ℝ)/k

theorem wide_coarse (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (s : (Fintype.card V:ℝ) ≤ m+1) (t : 1 ≤ m) :
    starContrast p R d k ≤ exp (gapShare d k * log (2*m*loss k)) := by
  obtain ⟨a,_,b⟩ := jump_bound hd hk.le hp pl e
  have v := zero_lt_one.trans_le a
  have g := zero_lt_one.trans_le (loss_ge (hd.trans hk.le))
  have z : 0 < k := by omega
  have w : min (Fintype.card V:ℝ) P⁻¹ ≤ 2*m := (min_le_left _ _).trans (by linarith)
  have f := b.trans (pow_le_pow_left₀ (mul_nonneg
    (le_min (Nat.cast_nonneg _) (inv_nonneg.mpr hp.le)) g.le)
    (mul_le_mul_of_nonneg_right w g.le) _)
  have u := Real.log_le_log (pow_pos v _) f
  rw [log_pow,log_pow] at u
  rw [← log_le_log_iff v (exp_pos _),log_exp,gapShare,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < (k:ℝ)),mul_comm]
  exact u

theorem wide_probe (hd : 2 ≤ d) (hk : d < k) (t : 1 ≤ m) (v : 0 < θ) :
    min (θ*loss k) (exp (gapShare d k * log (θ*m*loss k))) ≤ (1+θ)*wideModel m d k := by
  let B := θ*m*loss k
  let q := rootWidth B k
  have j := hd.trans hk.le
  have z := (retained_spec j).1
  have g : 0 < loss k := inv_pos.mpr z
  have a : 0 < B := by unfold B; positivity
  have p : 0 < q := exp_pos _
  have f : q^k = B⁻¹ := root_width_power j a
  have w : B*q^d = exp (gapShare d k * log B) := by
    have r : 0 < k := by omega
    rw [show q = exp (-(log B / k)) from rfl,← exp_nat_mul,
      ← exp_log a,← exp_add]
    simp only [log_exp,gapShare,Nat.cast_sub hk.le]
    congr 1
    field_simp
    ring
  have u : m*q^k = retained k/θ := by
    rw [f]
    unfold B loss
    field_simp
  have i := mul_le_mul_of_nonneg_left (wide_opt_all t hd hk p.le)
    (show (0:ℝ) ≤ 1+θ by positivity)
  have r : (1+θ)/(retained k+m*q^k) = θ*loss k := by
    rw [u,loss]
    field_simp
    ring
  refine le_trans (le_of_eq ?_) i
  change min (θ*loss k) (exp (gapShare d k * log B)) = _
  rw [← mul_div_assoc,mul_div_right_comm,r,mul_min_of_nonneg _ _ (by positivity : 0 ≤ θ*loss k),mul_one,
    ← w]
  unfold B
  ring_nf

end FormalResearch.Discrete.Paths.Fan
