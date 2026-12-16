import FormalResearch.Discrete.FanORFloor

/-!
# Clipping on a bounded interval

Take advantage of q being at most p^(−s), rather than needing
a scalar lower bound valid all the way to infinity.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def inversePrice (s d : ℕ) (P : ℝ) := (priceAt s d P)⁻¹

def belowClip (d : ℕ) (B W L : ℝ) :=
  W ≤ L ∧ ∀ x : ℝ, 0 ≤ x → B*x ≤ 1 → W + L*(x-1) ≤ clip d x

theorem clip_average {W L : ℝ} (hp : 0 < Paths.density p R)
    (e : belowClip d (Paths.density p R ^ U.card) W L) :
    W * baseAt p R U ≤ normal d p R U := by
  have g : (iid I (p 1)).av (fun x => W + L*(ratioAt p R U x-1)) ≤ normal d p R U := by
    apply Law.av_le
    intro x
    apply e.2 _ (ratio_nonneg _ _ _ _)
    rw [ratioAt,mul_div_cancel₀ _ (pow_pos hp _).ne']
    exact Law.mass_one _ _
  rw [Law.av_add,Law.av_scale,Law.av_sub,ratio_mean,Law.av_const,Law.av_const] at g
  linarith only [g,mul_le_mul_of_nonneg_right e.1 (sub_nonneg.mpr (base_ge hp U))]

theorem inverse_bounds (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    0 < inversePrice s d P ∧ inversePrice s d P ≤ 1 := by
  have g := (generic_price hs hd hp pl).1
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le g),inv_le_one_of_one_le₀ g⟩

theorem price_from_line (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    {W L : ℝ} (e : belowClip d (P^s) W L) :
    W ≤ inversePrice s d P := by
  rcases le_or_gt W 0 with w|w
  · exact w.trans (inverse_bounds hs hd hp pl).1.le
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
  have b : AtDensity (biclique s d) P W⁻¹ := by
    intro V _ p R f
    apply rect_atomic_at r (by omega) (by rwa [f]) w
    exact clip_average (L:=L) (by rwa [f]) (by rwa [f,u,j])
  exact (le_inv_comm₀ w (zero_lt_one.trans_le (generic_price hs hd hp pl).1)).mpr
    (optimumAt_le b hp pl.le)

theorem power_line (hd : 2 ≤ d) (hp : 0 < P) (pl : P ≤ 1) :
    belowClip d P (P^(d-1)) (P^(d-1)*d) := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨le_mul_of_one_le_right (by positivity) h,?_⟩
  intro x hx b
  have t := tangent (by norm_num : (0:ℝ) ≤ 1) hx d
  rw [one_pow,one_pow,mul_one] at t
  have g : P^(d-1)+P^(d-1)*d*(x-1) ≤ P^(d-1)*x^d := by
    linarith only [mul_le_mul_of_nonneg_left t (pow_nonneg hp.le (d-1))]
  refine g.trans (le_min ?_ (mul_le_of_le_one_left (pow_nonneg hx _) (pow_le_one₀ hp.le pl)))
  have eq : x^d = x^(d-1)*x := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [eq,← mul_assoc,← mul_pow]
  exact mul_le_of_le_one_left hx (pow_le_one₀ (by positivity) b)

theorem dense_upper (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    P^(s*(d-1)) ≤ inversePrice s d P := by
  rw [pow_mul]
  exact price_from_line hs hd hp pl
    (power_line hd (pow_pos hp s) (pow_le_one₀ hp.le pl.le))

end FormalResearch.Discrete.Paths.Fan
