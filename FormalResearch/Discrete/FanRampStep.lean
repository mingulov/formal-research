import FormalResearch.Discrete.FanRampSlice

/-!
# An additive recurrence for the optimal price

The premium row contribution is replenished. Only the remainder
pays for the extra leaf, up to a controlled error.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {t A : ℝ}

theorem refill_step (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (n : 0 ≤ t) (y : A = baseShare p R P) :
    A + (1-A)*t*(starMass d p R-A-tagCount p P*t^d) ≤ starMass (d+1) p R := by
  let D := starCopies 1 (d+1)
  let i : Fin 1 ⊕ Fin 1 × Fin (d+1) := Sum.inl 0
  let K := children D i
  have r : Rectangle D {i} K := Fan.one_copy (show 0 < d+1 by omega)
  obtain ⟨j,hj⟩ := r.2.1
  let J := K.erase j
  have s : Rectangle D {i} (insert j J) := by unfold J; rwa [insert_erase hj]
  have z : J.card = d := by rw [show J = K.erase j by rfl,card_erase_of_mem hj,
    show K.card = d+1 from copies_active (0:Fin 1) (d+1),Nat.add_sub_cancel]
  have g : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨w,_,v⟩ := single_price hd hp pl e
  have a := star_mono (Fan.one_copy (by omega : 0 < d)) (smaller_star s g)
    (by rw [copies_active,z]) (hp.trans_eq e.symm) v
  have l := y.trans_le (base_retained (show 2 ≤ d+1 by omega) hp pl e)
  have m := refill_transfer s g (notMem_erase _ _) hp pl w
    (star_copy_value hd hp pl e).2.1 e a n y l
  rw [z] at m
  exact m

theorem refill_iterate (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (n : 0 ≤ t) (u : t ≤ 1) (y : A = baseShare p R P) (h : ℕ) :
    A + ((1-A)*t)^h*(starMass d p R-A) ≤ starMass (d+h) p R + h*(tagCount p P*t^d) := by
  obtain ⟨z,l⟩ := base_bounds hp e
  rw [← y] at z l
  have b := mul_nonneg (sub_nonneg.mpr l) n
  have a : (1-A)*t ≤ 1 := (mul_le_of_le_one_left n (sub_le_self 1 z.le)).trans u
  have m := zero_le_one.trans (count_ge_one p hp pl.le)
  induction h with
  | zero => simp
  | succ h ih =>
    have j := refill_step (show 2 ≤ d+h by omega) hp pl e n y
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one n u (Nat.le_add_right d h)) m
    have g := mul_le_of_le_one_left (mul_nonneg m (pow_nonneg n d)) a
    have f := mul_le_mul_of_nonneg_left q b
    rw [pow_succ,Nat.cast_succ,← Nat.add_assoc]
    linarith only [j,mul_le_mul_of_nonneg_left ih b,
      mul_le_mul_of_nonneg_left g (Nat.cast_nonneg h : 0 ≤ (h:ℝ)),f,g]

theorem refill_normal (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (n : 0 ≤ t) (u : t ≤ 1) (y : A = baseShare p R P) (h : ℕ) :
    starMass d p R * (A+(1-A)^(h+1)*t^h) ≤ starMass (d+h) p R + h*(tagCount p P*t^d) := by
  obtain ⟨z,l⟩ := base_bounds hp e
  rw [← y] at z l
  have b := mul_nonneg (sub_nonneg.mpr l) n
  have a : (1-A)*t ≤ 1 := (mul_le_of_le_one_left n (sub_le_self 1 z.le)).trans u
  refine le_trans ?_ (refill_iterate hd hp pl e n u y h)
  have v := mul_nonneg (mul_nonneg z.le (sub_nonneg.mpr (star_copy_value hd hp pl e).2.1))
    (sub_nonneg.mpr (pow_le_one₀ (n:=h) b a))
  rw [mul_pow] at v
  rw [mul_pow,pow_succ]
  linarith only [v]

end FormalResearch.Discrete.Paths.Fan
