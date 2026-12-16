import FormalResearch.Discrete.FanTail

/-!
# A density-sensitive tangent bound

Move the tangent point slightly so that small scores cost only a
small fraction of the full clipping budget. Large scores are paid
with a separate overflow term.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def shift (η : ℝ) (d : ℕ) := 1/(η*((d:ℝ)-1))
def rent (η : ℝ) (d : ℕ) := retained d - shift η d

theorem shift_pos (hη : 0 < η) (hd : 2 ≤ d) : 0 < shift η d := by
  have t : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  unfold shift
  have a := sub_pos.mpr t
  positivity

theorem rent_price (hη : 0 < η) (hd : 2 ≤ d) (hx : 0 ≤ x) :
    x-1+rent η d ≤ η*x^d := by
  let t := 1 + shift η d
  have up := shift_pos hη hd
  have tp : 0 < t := by unfold t; positivity
  have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have w : 1 ≤ η*t^(d-1) := by
    have q := one_add_mul_le_pow (show -2 ≤ shift η d by linarith) (d-1)
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at q
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q hη.le)
    have g : η * (((d:ℝ)-1) * shift η d) = 1 := by
      unfold shift
      have z := sub_pos.mpr dp
      field_simp
    linarith only [g,hη]
  have z := mul_le_mul_of_nonneg_left
    ((clip_floor hd (div_nonneg hx tp.le)).trans (min_le_right _ _)) tp.le
  rw [div_pow,mul_add,mul_sub,mul_div_cancel₀ _ tp.ne',
    show t^d = t*t^(d-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)],
    ← mul_div_assoc,mul_div_mul_left _ _ tp.ne'] at z
  have b : x^d/t^(d-1) ≤ η*x^d := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left w (pow_nonneg hx d)]
  refine le_trans ?_ (z.trans b)
  unfold t rent
  linarith only [mul_nonneg up.le (retained_spec hd).1.le]

theorem rent_clip (hd : 2 ≤ d) (pl : P ≤ 1) (hη : 0 < η) (small : retained d ≤ η)
    (hx : 0 ≤ x) :
    x-1+rent η d ≤ (1-P+5*η)*clip d x + overflow η P x := by
  have pos := shift_pos hη hd
  have ov : 0 ≤ overflow η P x := by unfold overflow; split <;> linarith
  have a : η ≤ 1-P+5*η := by linarith
  rcases le_total x 1 with h|h
  · have g := pow_le_pow_of_le_one hx h (by omega : 1 ≤ d)
    rw [pow_one] at g
    rw [clip,min_eq_right g]
    exact (rent_price hη hd hx).trans ((mul_le_mul_of_nonneg_right a
      (pow_nonneg hx _)).trans (le_add_of_nonneg_right ov))
  have g := pow_le_pow_right₀ h (by omega : 1 ≤ d)
  rw [pow_one] at g
  rw [clip,min_eq_left g]
  unfold overflow rent
  split
  · linarith only [pos,(retained_spec hd).2,mul_nonneg (hη.le.trans a) hx]
  · rename_i e
    linarith only [e,pos,small,mul_le_mul_of_nonneg_left h hη.le]

end FormalResearch.Discrete.Paths.Fan
