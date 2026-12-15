import FormalResearch.Discrete.FanVacancy

/-!
# From the scalar relaxation to a simultaneous sampler

The normalizing moment is harmless near density one; the charge
for not being one is controlled explicitly by the total deficit.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem scale_budget (hd : 2 ≤ d) (hp : 0 < P) (pl : P ≤ 1) (s : ℕ) :
    1-P^s ≤ totalLoss s d P / d := by
  rw [totalLoss,scaleLoss,mul_left_comm,mul_div_cancel_left₀ _
    (show (d:ℝ) ≠ 0 by positivity)]
  exact (at_least_one_trial _ hp.le pl).2

theorem total_nn (s d : ℕ) (pl : P ≤ 1) : 0 ≤ totalLoss s d P :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr pl))

theorem iid_le_one (hs : 1 ≤ s) (h : 0 ≤ L) : iidValue s L ≤ 1 := by
  refine csInf_le (show BddBelow (iidValues s L) from ⟨0,?_⟩) (iid_const hs h)
  rintro z ⟨V,inst,v,g,_,_,rfl⟩
  exact av_nn _ (fun x => payoff_nn _ _)

def iidError (d : ℕ) (L : ℝ) := L*(L+2)/d

theorem vacancy_floor (hs : 1 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R) :
    let L := totalLoss U.card d (Paths.density p R)
    (iidValue U.card L - iidError d L) * baseAt p R U ≤ normal d p R U := by
  intro L
  let M := baseAt p R U
  let B := Paths.density p R ^ U.card
  have n : 1 ≤ M := base_ge hp U
  have u : B * M ≤ 1 := by
    unfold B M baseAt
    rw [mul_div_cancel₀ _ (pow_pos hp _).ne']
    exact Law.av_bound _ (fun _ => Law.mass_one _ _)
  have pl : Paths.density p R ≤ 1 := Law.mass_one _ _
  have l : 0 ≤ L := total_nn _ _ pl
  have c : M-1 ≤ L/d * M := by
    have e : 1-B ≤ L/d := scale_budget hd hp pl _
    linarith only [u,mul_le_mul_of_nonneg_right e (zero_le_one.trans n)]
  have t : iidError d L = (L+1)/d * L + L/d := by unfold iidError; ring
  have b : iidValue U.card L - (L+1)/d * L ≤ normal d p R U := vacancy_bound hd hp U
  rw [t]
  change _ * M ≤ _
  linarith only [b,c,mul_le_mul_of_nonneg_right (iid_le_one hs l)
    (sub_nonneg.mpr n),mul_nonneg (show 0 ≤ (L+1)/d * L by positivity) (sub_nonneg.mpr n)]

theorem iid_floor (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    let L := totalLoss s d P
    iidValue s L - iidError d L ≤ inversePrice s d P := by
  intro L
  let W := iidValue s L - iidError d L
  rcases le_or_gt W 0 with w|w
  · exact w.trans (inverse_bounds hs hd hp pl).1.le
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
  have k : AtDensity (biclique s d) P W⁻¹ := by
    intro V _ p R f
    apply rect_atomic_at r (by omega) (by rwa [f]) w
    have t := vacancy_floor (U:=U) (by omega) (d:=J.card) (by omega)
      (p:=p) (R:=R) (by rwa [f])
    dsimp only at t
    rw [u,f] at t
    rw [j] at *
    exact t
  exact (le_inv_comm₀ w (zero_lt_one.trans_le (generic_price hs hd hp pl).1)).mpr
    (optimumAt_le k hp pl.le)

end FormalResearch.Discrete.Paths.Fan
