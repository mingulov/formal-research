import FormalResearch.Discrete.FanMaskTest

/-!
# Dimension-free critical window for the pointwise price

At total expected deficit L=sd(1−p), the inverse price is within
L(L+2)/d of a scalar iid optimization, regardless of s.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem calibrated_ceiling (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    let L := totalLoss s d P
    P^s * inversePrice s d P * ((P^s)^d * exp L) ≤ iidValue s L := by
  intro L
  let D := (P^s)^d * exp L
  have n : 0 < D := by unfold D; positivity
  apply le_csInf (show (iidValues s L).Nonempty from ⟨_,iid_const hs (total_nn _ _ pl.le)⟩)
  rintro z ⟨V,inst,w,f,a,e,rfl⟩
  obtain ⟨v,_⟩ := w.exists_pos
  obtain ⟨q,b,u⟩ := calibrated_mask hs hd hp a e
  obtain ⟨U,J,r,i,j⟩ := biclique_spec hs hd
  refine (le_div_iff₀ n).mp (price_from_test hs hd hp pl ?_)
  intro C h
  have g := mask_test h (U:=U) (J:=J) (fun k hk => by rw [r.2.2,if_pos hk])
    r.2.1 hp pl v q b (f:=f) (by rwa [j])
  dsimp only at g
  rw [i,j] at g
  rw [← mul_div_assoc,le_div_iff₀ n]
  change exp L * _ ≤ C * trialValue s L w f at g
  unfold D
  linarith only [g]

theorem iid_ceiling (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    let L := totalLoss s d P
    inversePrice s d P - iidError d L ≤ iidValue s L := by
  intro L
  let B := P^s
  let D := B^d*exp L
  let H := inversePrice s d P
  have u : 0 < H ∧ H ≤ 1 := inverse_bounds hs hd hp pl
  have v : B ≤ 1 := pow_le_one₀ hp.le pl.le
  have e : 1-L*(1-P) ≤ D ∧ D ≤ 1 := cost_exp _ _ hp pl.le
  have l : 0 ≤ L := total_nn _ _ pl.le
  have c : 1-B ≤ L/d := scale_budget hd hp pl.le _
  have g : B ≤ P := by
    have z := pow_le_pow_of_le_one hp.le pl.le hs
    rwa [pow_one] at z
  have f : 1-P ≤ L/d := (sub_le_sub_left g 1).trans c
  have t : 1-B*D ≤ iidError d L := by
    have y : iidError d L = L*(L/d)+2*(L/d) := by unfold iidError; ring
    rw [y]
    linarith only [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr e.2),e.1,c,
      mul_le_mul_of_nonneg_left f l,div_nonneg l (Nat.cast_nonneg d)]
  have p : 0 ≤ D := by unfold D B; positivity
  have z : B*H*D ≤ iidValue s L := calibrated_ceiling hs hd hp pl
  have k := mul_le_mul_of_nonneg_right u.2 (sub_nonneg.mpr
    (mul_le_one₀ v p e.2))
  change H - _ ≤ _
  linarith only [z,k,t]

theorem critical_window (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    let L := (s:ℝ)*d*(1-P)
    |(priceAt s d P)⁻¹ - iidValue s L| ≤ L*(L+2)/d := by
  rw [mul_assoc (s:ℝ)]
  change |inversePrice s d P - iidValue s (totalLoss s d P)| ≤ iidError d (totalLoss s d P)
  rw [abs_le]
  have a := iid_floor hs hd hp pl
  have b := iid_ceiling hs hd hp pl
  constructor <;> linarith only [a,b]

end FormalResearch.Discrete.Paths.Fan
