import FormalResearch.Discrete.FanRelative

/-!
# The correction is always strictly positive

A single binary target witnesses a nontrivial gap even if the
two dimensions or the density place us outside every limit regime.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def slopeMass (s : ℕ) (P : ℝ) := s*(1-P)*P^(s-1)
def pushAt (s d : ℕ) (P : ℝ) := (slopeMass s P/4)^(((d-1:ℕ):ℝ)⁻¹)

theorem slope_mass (hs : 1 ≤ s) (hp : 0 < P) (pl : P < 1) :
    0 < slopeMass s P ∧ slopeMass s P ≤ 1 := by
  have g := tangent hp.le (by norm_num : (0:ℝ) ≤ 1) s
  rw [one_pow] at g
  have a := sub_pos.mpr pl
  unfold slopeMass
  exact ⟨by positivity,by linarith only [g,pow_nonneg hp.le s]⟩

theorem push_spec (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    0 < pushAt s d P ∧ pushAt s d P < 1 ∧ pushAt s d P ^ (d-1) = slopeMass s P/4 := by
  obtain ⟨a,b⟩ := slope_mass hs hp pl
  have g : (0:ℝ) < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
  unfold pushAt
  exact ⟨by positivity,Real.rpow_lt_one (by positivity) (by linarith) (by positivity),
    Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩

theorem capped_drop {u x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) (hu : 0 ≤ u) (b : u ≤ 1)
    (huv : u ≤ (s:ℝ)*(1-x)) : u/2 ≤ 1-x^s := by
  have q := one_add_mul_le_pow (show -2 ≤ 1-x by linarith) s
  have z : (1+u)*x^s ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ((add_le_add_right huv _).trans q)
      (pow_nonneg hx s)) ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) hx) (by nlinarith [sq_nonneg (1-x)])
  apply le_of_mul_le_mul_left _ (show 0 < 1+u by linarith)
  linarith only [z,mul_le_of_le_one_left hu b]

theorem or_deficit (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    {u : ℝ} (a : 0 < u) (b : u < 1) :
    slopeMass s P * u / 2 - u^d ≤ 1-inversePrice s d P := by
  let z := P^s*u
  have z₀ : 0 < z := by unfold z; positivity
  have l : z < P := (mul_lt_of_lt_one_right (pow_pos hp s) b).trans_le
    (by simpa using pow_le_pow_of_le_one hp.le pl.le hs)
  have z₁ := l.trans pl
  let w := (P-z)/(1-z)
  have g := sub_pos.mpr z₁
  have w₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr l.le) g.le
  have e : w*(1-z)=P-z := div_mul_cancel₀ _ g.ne'
  have w₁ : w ≤ P := (div_le_iff₀ g).mpr (by linarith [mul_le_of_le_one_left z₀.le pl.le])
  have t := (or_floor hs hd hp pl w₀ (w₁.trans pl.le) z₀.le z₁.le
    (by linarith only [e])).1
  rw [show z/P^s=u from mul_div_cancel_left₀ _ (pow_pos hp _).ne'] at t
  have f : inversePrice s d P ≤ (w/P)^s + u^d := by
    apply le_of_mul_le_mul_left _ (pow_pos hp s)
    rw [mul_add,div_pow,mul_div_cancel₀ _ (pow_pos hp _).ne']
    exact t
  obtain ⟨m,n⟩ := slope_mass hs hp pl
  have h : slopeMass s P * u ≤ (s:ℝ)*(1-w/P) := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm P (s:ℝ),mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
    have k : P*P^(s-1)*u=z := by
      unfold z
      rw [← pow_succ',Nat.sub_add_cancel hs]
    have v := mul_nonneg (sub_nonneg.mpr w₁) z₀.le
    unfold slopeMass
    linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg s),
      congrArg (fun y : ℝ => s*y) e,congrArg (fun y : ℝ => s*(1-P)*y) k]
  have v := capped_drop (div_nonneg w₀ hp.le) ((div_le_one hp).mpr w₁)
    (mul_nonneg m.le a.le) (mul_le_one₀ n a.le b.le) h
  linarith only [v,f]

theorem positive_price (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    0 < pushAt s d P ^ d ∧ pushAt s d P ^ d ≤ 1-inversePrice s d P ∧ 1 < priceAt s d P := by
  obtain ⟨a,b,t⟩ := push_spec hs hd hp pl
  have h := or_deficit hs hd hp pl a b
  have g : pushAt s d P ^ d = slopeMass s P/4 * pushAt s d P := by
    rw [← t,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have l : pushAt s d P ^ d ≤ 1-inversePrice s d P := by linarith only [g,h]
  have q := pow_pos a d
  refine ⟨q,l,?_⟩
  have i : inversePrice s d P < 1 := by linarith only [q,l]
  exact (inv_lt_one₀ (zero_lt_one.trans_le (generic_price hs hd hp pl).1)).mp i

end FormalResearch.Discrete.Paths.Fan
