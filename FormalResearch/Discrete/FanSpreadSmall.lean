import FormalResearch.Discrete.FanSpreadDense

/-!
# Cheap low columns and the saving from disjoint binary supports
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

/-- The entire earlier block can use a low column at bounded cost
provided the mass of the high column is at most the nominal power. -/
theorem spread_low (hp : 0 < P) (pl : P < 1) (ha : 1 ≤ a)
    (n : 0 ≤ β) (v : β ≤ P^a) (e : (1-β)*L+β*h = P) (u : h ≤ 1) :
    (a:ℝ)*(P-L) ≤ P := by
  have m := pow_le_pow_of_le_one hp.le pl.le ha
  rw [pow_one] at m
  have g := tangent hp.le zero_le_one a
  rw [one_pow] at g
  have j : (a:ℝ)*P^a*(1-P) ≤ P*(1-P^a) := by
    calc
      _ = P*((a:ℝ)*P^(a-1)*(1-P)) := by
        rw [show P^a = P*P^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g hp.le
  have t : (1-β)*(P-L) ≤ β*(1-P) := by
    linarith only [e,mul_le_mul_of_nonneg_left u n]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ((v.trans m).trans_lt pl))
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg a),j,
    mul_le_mul_of_nonneg_left v (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr pl.le)),
    mul_le_mul_of_nonneg_left v hp.le]

theorem spread_low_mass (hp : 0 < P) (pl : P < 1) (ha : 1 ≤ a)
    (n : 0 ≤ β) (v : β ≤ P^a) (f : a = 1 → β ≤ P/2)
    (e : (1-β)*L+β*h = P) (l : L ≤ P) (u : h ≤ 1) :
    P/2 ≤ L := by
  rcases ha.eq_or_lt with z|z
  · have r := f z.symm
    have nl : 0 ≤ L := nonneg_of_mul_nonneg_right
      (by linarith only [e,mul_le_mul_of_nonneg_left u n,r,hp] : 0 ≤ (1-β)*L)
      (by linarith only [r,pl])
    linarith only [e,r,mul_le_mul_of_nonneg_left u n,mul_nonneg n nl]
  have a' : (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  linarith only [spread_low hp pl ha n v e u,
    mul_le_mul_of_nonneg_right a' (sub_nonneg.mpr l)]

theorem spread_low_fee (ha : 1 ≤ a) (w : (a:ℝ)*(P-L) ≤ P) (f : P/2 ≤ L) :
    P ≤ (1+2/a)*L := by
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [w,f]

theorem spread_disjoint_low (hp : 0 < P) (pl : P < 1) (ha : 1 ≤ a)
    (n : 0 ≤ β) (v : β ≤ P^a) (f : a = 1 → β ≤ P/2)
    (e : (1-β)*L+β*h = P) (l : L ≤ P) (u : h ≤ 1) (d : P ≤ h) (o : L+h ≤ 1) :
    P ≤ 1/2 ∧ β ≤ 1/4 ∧ P ≤ (1+4*((1-2*P)*P^(a-1)))*L := by
  have r := spread_low_mass hp pl ha n v f e l u
  have b : β < P := by
    rcases ha.eq_or_lt with z|z
    · exact lt_of_le_of_lt (f z.symm) (by linarith)
    have k := pow_le_pow_of_le_one hp.le pl.le (show 2 ≤ a by omega)
    exact (v.trans k).trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right hp pl)
  have t : β ≤ 1/2 := by
    by_contra! g
    linarith only [e,b,mul_le_mul_of_nonneg_left o n,
      mul_nonneg (by linarith only [g] : 0 ≤ 2*β-1) (by linarith only [r,hp] : 0 ≤ L)]
  have h' : P ≤ 1/2 := by
    by_contra! bad
    have y : L ≤ 1/2 := by linarith only [o,d,bad]
    linarith only [e,mul_le_mul_of_nonneg_left o n,
      mul_nonneg (by linarith only [t] : 0 ≤ 1-2*β) (by linarith only [y] : 0 ≤ 1/2-L),bad]
  have g : β ≤ 1/4 := by
    rcases ha.eq_or_lt with z|z
    · linarith only [f z.symm,h']
    have k := pow_le_pow_of_le_one hp.le pl.le (show 2 ≤ a by omega)
    exact (v.trans k).trans ((pow_le_pow_left₀ hp.le h' 2).trans (by norm_num))
  have m : P-L ≤ 2*β*(1-2*P) := by
    linarith only [e,mul_le_mul_of_nonneg_left o n,mul_le_mul_of_nonneg_right g (sub_nonneg.mpr l)]
  have w : 0 ≤ 1-2*P := by linarith only [h']
  rw [show P^a = P*P^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha]] at v
  refine ⟨h',g,?_⟩
  linarith only [m,mul_le_mul_of_nonneg_right v w,
    mul_le_mul_of_nonneg_left r (mul_nonneg w (pow_nonneg hp.le (a-1)))]

end FormalResearch.Discrete.Paths.Fan
