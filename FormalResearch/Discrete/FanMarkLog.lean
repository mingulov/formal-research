import FormalResearch.Discrete.FanMarkLimit

/-!
# Logarithmic price for every repeated row

Taking an appropriate permission rate leaves exactly 1/d from
all ordinary distinct tuples. The remaining term has one pin only.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {A : Pattern 2 I E} {U J : Finset I} {C p : ℝ} {s : ℕ}

theorem permission_rate (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < p) (pl : p < 1) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v^(s*d)/p^s = 1/d ∧
      (s:ℝ)*(1-v)/(1-p*v) ≤ (log d - s*log p)/(d*(1-p)) := by
  let L := log d - s*log p
  let x := L/(s*(d:ℝ))
  have sp : 0 < (s:ℝ) := by positivity
  have dl : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have dp : 0 < (d:ℝ) := by positivity
  have pn := sub_pos.mpr pl
  have lp : 0 < L := sub_pos.mpr ((mul_neg_of_pos_of_neg sp (log_neg hp pl)).trans (log_pos dl))
  have xp : 0 < x := by unfold x; positivity
  have u : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  refine ⟨exp (-x),exp_pos _,u,?_,?_⟩
  · rw [← exp_nat_mul,Nat.cast_mul,show (s:ℝ)*d * -x = s*log p - log d from by
      unfold x L; field_simp; ring,exp_sub,exp_log dp,exp_nat_mul,exp_log hp]
    field_simp
  have z : 1-exp (-x) ≤ x := by linarith only [add_one_le_exp (-x)]
  have g : 1-p ≤ 1-p*exp (-x) := sub_le_sub_left (mul_le_of_le_one_right hp.le u) _
  calc
    _ ≤ (s:ℝ)*x/(1-p) := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left z sp.le) (pn.le.trans g)).trans
        (div_le_div_of_nonneg_left (by positivity) pn g)
    _ = _ := by unfold x L; field_simp

theorem repeated_log_at (h : AtDensity A p C) (r : Repeats A U J) (hs : 1 ≤ U.card)
    (hd : 2 ≤ J.card) (hp : 0 < p) (pl : p < 1) :
    J.card*(1-p) ≤ C * (log J.card - U.card*log p + (1-p)) := by
  obtain ⟨v,vp,vl,eq,low⟩ := permission_rate hs hd hp pl
  have ne : J.Nonempty := card_pos.mp (by omega)
  have a := repeated_mark_at h r ne hp pl vp.le vl
  rw [eq] at a
  have b := a.trans (mul_le_mul_of_nonneg_left (add_le_add_left low _)
    (zero_le_one.trans (at_least_one h hp pl.le)))
  have pn := sub_pos.mpr pl
  have dp : 0 < (J.card:ℝ) := by positivity
  have e : (log J.card - U.card*log p)/(J.card*(1-p)) + 1/J.card =
      (log J.card - U.card*log p + (1-p))/(J.card*(1-p)) := by field_simp
  rwa [e,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at b

theorem repeated_log (h : Universal A C) (r : Repeats A U J) (hs : 1 ≤ U.card)
    (hd : 2 ≤ J.card) (hp : 0 < p) (pl : p < 1) :
    J.card*(1-p) ≤ C * (log J.card - U.card*log p + (1-p)) :=
  repeated_log_at (at_density h hp) r hs hd hp pl

end FormalResearch.Discrete.Paths.Fan
