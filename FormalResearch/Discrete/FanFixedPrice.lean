import FormalResearch.Discrete.FanPressure

/-!
# The sharp order at fixed density

The constants in this comparison depend only on P. This theorem
does not interchange the density supremum with any limit.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def scaleAt (s d : ℕ) := 1+(d:ℝ)/(log d+s)

theorem fixed_density (hp : 0 < P) (pl : P < 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s d : ℕ, 2 ≤ s → 2 ≤ d →
      a * scaleAt s d ≤ priceAt s d P ∧ priceAt s d P ≤ b * scaleAt s d := by
  let L := -log P
  let u := min 1 L
  have lp : 0 < L := neg_pos.mpr (Real.log_neg hp pl)
  have up : 0 < u := lt_min zero_lt_one lp
  have ul : u ≤ L := min_le_right _ _
  have un : u ≤ 1 := min_le_left _ _
  have pn := sub_pos.mpr pl
  refine ⟨(1-P)/(2*(1+L)),2/u,by positivity,by positivity,?_⟩
  intro s d hs hd
  let C := priceAt s d P
  have sp : (2:ℝ) ≤ s := by exact_mod_cast hs
  have dp : (2:ℝ) ≤ d := by exact_mod_cast hd
  have g : 0 < log (d:ℝ) := log_pos (by linarith)
  have j := Real.log_nonneg (by linarith : 1 ≤ (d:ℝ)-1)
  have e := pressure hs hd hp pl
  have pos : 0 < log d + (s:ℝ) := by positivity
  obtain ⟨one,cost⟩ := price_distance hs hd hp pl
  have cn : 0 < C := zero_lt_one.trans_le one
  constructor
  · have w : (1-P)*d / (log d - s*log P + (1-P)) ≤ C :=
      (le_max_right _ _).trans (biclique_cost hs hd hp pl).1
    have low : 0 < log d - s*log P + (1-P) := by
      have neg := mul_neg_of_pos_of_neg (by positivity : 0 < (s:ℝ)) (Real.log_neg hp pl)
      linarith
    have base : log d - s*log P + (1-P) ≤ (1+L)*(log d+s) := by
      change 0 < -log P at lp
      unfold L
      linarith only [mul_nonneg lp.le g.le,sp,hp]
    have q := ((div_le_iff₀ low).mp w).trans (mul_le_mul_of_nonneg_left base cn.le)
    have z : (1-P)*((d:ℝ)/(log d+s)) ≤ C*(1+L) := by
      rw [← mul_div_assoc,div_le_iff₀ pos,mul_assoc]
      exact q
    have v : 1-P ≤ C*(1+L) :=
      le_trans (by linarith : 1-P ≤ C) (le_mul_of_one_le_right cn.le (by linarith))
    rw [scaleAt,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change _ ≤ C*_
    linarith only [z,v]
  have budget : u*(log d+s) ≤ 2*(log ((d:ℝ)-1)-s*log P) := by
    have a := mul_le_mul_of_nonneg_left (log_cost hd) up.le
    have b := mul_le_mul_of_nonneg_right un j
    have t := mul_le_mul_of_nonneg_right ul (Nat.cast_nonneg s)
    have v := mul_le_mul_of_nonneg_left sp up.le
    unfold L at t
    linarith only [a,b,t,v,j,up]
  have q : u*(C-1) ≤ 2*((d:ℝ)/(log d+s)) := by
    rw [← mul_div_assoc,le_div_iff₀ pos]
    have z := mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr one)
    unfold C
    linarith only [z,cost]
  rw [scaleAt,div_mul_eq_mul_div,le_div_iff₀ up]
  change C*u ≤ _
  linarith only [q,un]

end FormalResearch.Discrete.Paths.Fan
