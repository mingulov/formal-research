import FormalResearch.Discrete.FanBridgeError

/-!
# Paying for the lost mass on every nontrivial projection
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s : ℕ} {P m : ℝ}

theorem brush_half (h : 3 ≤ s) :
    1 + retained s ≤ s*((1+corner s)/2)^(s-1) := by
  obtain ⟨n,l,k⟩ := corner_spec (by omega : 2 ≤ s)
  let u := corner s
  let z := (1-u)/(2*u)
  have e : z*(2*u) = 1-u := div_mul_cancel₀ _ (by positivity : 2*u ≠ 0)
  have p : 0 ≤ z := div_nonneg (sub_nonneg.mpr l.le) (by positivity)
  have a := one_add_mul_le_pow (by linarith : -2 ≤ z) (s-1)
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at a
  have b : retained s ≤ (s-1:ℝ)*z := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
    change 2*u*retained s ≤ _
    have q : 2*u*retained s ≤ (s-1:ℝ)*(1-u) := brush_slope h
    linarith only [q,congrArg (fun x : ℝ => (s-1:ℝ)*x) e]
  have f : (1+u)/2 = u*(1+z) := by linarith only [e]
  change _ ≤ s*((1+u)/2)^(s-1)
  rw [f,mul_pow,← mul_assoc,show (s:ℝ)*u^(s-1) = 1 from k,one_mul]
  exact (add_le_add_right b _).trans a

theorem brush_shift (h : 3 ≤ s) (hp : 0 < P) (pl : P ≤ 1) (z : m ≤ 1) :
    retained s+retained s*P*((1-corner s)/2-m) ≤ m+(1-m)^s := by
  have v : 2 ≤ s := by omega
  have t := (retained_spec v).1
  rcases le_total ((1-corner s)/2) m with r|r
  · linarith only [brush_tangent v z,
      mul_nonpos_of_nonneg_of_nonpos (mul_pos t hp).le (sub_nonpos.mpr r)]
  obtain ⟨n,l,_⟩ := corner_spec v
  let y := (1+corner s)/2
  have a := tangent (by unfold y; positivity : 0 ≤ y) (sub_nonneg.mpr z) s
  have b : 1+retained s*P ≤ (s:ℝ)*y^(s-1) :=
    le_trans (add_le_add_right (mul_le_of_le_one_right t.le pl) _) (brush_half h)
  have c := brush_tangent v (show (1-corner s)/2 ≤ 1 by linarith)
  have d : y = 1-(1-corner s)/2 := by unfold y; ring
  rw [d] at a b
  linarith only [a,c,mul_le_mul_of_nonneg_right b
    (show 0 ≤ 1-m-(1-(1-corner s)/2) by linarith)]

theorem brush_two_buffer (hp : 0 < P) (b : P^(2-1:ℕ) ≤ retained 2) (m : ℝ) :
    brushError 2 P ≤ retained 2*(P-P^2) ∧
    retained 2*(1-P*m)+brushError 2 P ≤ m+(1-m)^2 := by
  norm_num [retained,corner] at b ⊢
  have g : brushError 2 P = P/(4*(1+P)) := by norm_num [brushError,brushGeom,sum_range_succ]
  have t : 0 < 4*(1+P) := by positivity
  have j : brushError 2 P ≤ P/4 := by rw [g,div_le_iff₀ t]; nlinarith
  constructor
  · rw [g,div_le_iff₀ t]
    nlinarith only [mul_nonneg hp.le (show 0 ≤ 2-3*P^2 by nlinarith)]
  nlinarith only [j,sq_nonneg (m-1/2+3*P/8),
    mul_nonneg hp.le (show 0 ≤ 8/9-P by linarith)]

theorem brush_buffer (h : 2 ≤ s) (hp : 0 < P) (pl : P < 1)
    (b : P^(s-1) ≤ retained s) (z : m ≤ 1) :
    brushError s P ≤ retained s*(1-P) ∧ brushError s P ≤ retained s*(P-P^s) ∧
    retained s*(1-P*m)+brushError s P ≤ m+(1-m)^s := by
  have r := (retained_spec h).1
  obtain ⟨n,l,_⟩ := corner_spec h
  obtain ⟨a,_,_,c⟩ := brush_corner h
  constructor
  · have f : P^s ≤ 3/4 := (pow_le_pow_of_le_one hp.le pl.le (show s-1 ≤ s by omega)).trans
      (b.trans c)
    have q := mul_le_mul_of_nonneg_left (show 1 ≤ 4*(1-P^s) by linarith) r.le
    rw [← brush_geom_eq] at q
    rw [brushError,div_le_iff₀ (mul_pos (by norm_num) (brush_geom_pos h hp))]
    linarith only [b,q]
  rcases h.eq_or_lt with e|e
  · subst s
    exact brush_two_buffer hp b m
  have f := brush_error e hp b
  refine ⟨f.trans ?_,?_⟩
  · have g : P^s = P*P^(s-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ s)]
    have k := mul_le_mul_of_nonneg_left (show (1-corner s)/2 ≤ 1-P^(s-1) by linarith)
      (mul_pos r hp).le
    rw [g]
    linarith only [k]
  linarith only [f,brush_shift e hp pl.le z]

end FormalResearch.Discrete.Paths.Fan
