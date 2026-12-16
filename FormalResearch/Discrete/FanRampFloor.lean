import FormalResearch.Discrete.FanJumpWitness

/-!
# The premium floor in terms of normalized surviving mass

Let A be the available high-row mass divided by density, clipped
at one. A positive remainder forces another (1−A)^k of mass at
degree k, independently of any overlap pattern.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}

def baseShare (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :=
  min 1 (surviving p R P/P)

theorem base_bounds (hp : 0 < P) (e : Paths.density p R = P) :
    0 < baseShare p R P ∧ baseShare p R P ≤ 1 :=
  ⟨lt_min one_pos (div_pos (surviving_pos e) hp),min_le_left _ _⟩

theorem base_retained (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) : baseShare p R P ≤ starMass d p R := by
  apply le_of_mul_le_mul_left _ hp
  rw [baseShare,mul_min_of_nonneg _ _ hp.le,mul_one,mul_div_cancel₀ _ hp.ne']
  exact tail_lower hd hp pl e

theorem remainder_bill (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (z : 0 ≤ a) (l : a < P) :
    a/P + (1-a/P)^d ≤ orValue d P (remainingPoint P a) := by
  let Q := remainingPoint P a
  obtain ⟨⟨b,t⟩,_,_⟩ := remaining_spec hp pl z l
  have v := sub_pos.mpr (l.trans pl)
  have f : 1-a/P = (1-a)*Q := by unfold Q remainingPoint; field_simp
  have x := sub_pos.mpr ((div_lt_one hp).mpr l)
  have j : 1 ≤ d := by omega
  apply le_of_mul_le_mul_left _ hp
  rw [remaining_cap hd hp pl z l]
  refine le_min (mul_le_of_le_one_right hp.le ?_) ?_
  · have g := pow_le_pow_of_le_one x.le (sub_le_self 1 (div_nonneg z hp.le)) j
    rw [pow_one] at g
    linarith
  rw [mul_add,mul_div_cancel₀ _ hp.ne',f,mul_pow,← mul_assoc]
  apply add_le_add_right
  have m : (1-a)^d ≤ 1-a := by
    simpa using pow_le_pow_of_le_one v.le (sub_le_self _ z) j
  refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (pow_nonneg b _)
  · exact (mul_le_of_le_one_left (pow_nonneg v.le _) pl.le).trans m
  exact mul_le_of_le_one_right hp.le (m.trans (sub_le_self _ z))

theorem base_floor (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    let A := baseShare p R P
    A + (1-A)^d ≤ starMass d p R := by
  intro A
  by_cases f : P ≤ surviving p R P
  · have g := base_retained hd hp pl e
    have m : A = 1 := min_eq_left ((one_le_div hp).mpr f)
    rw [m,sub_self,zero_pow (by omega : d ≠ 0),add_zero]
    exact m.symm.trans_le g
  have l := lt_of_not_ge f
  let G (i y : V) := hit R y i
  have t := Fan.one_copy (show 0 < d by omega)
  have z := (surviving_pos e).le
  obtain ⟨a,_,_⟩ := remaining_spec hp pl z l
  have w := orValue_pos d hp pl a.1 a.2
  have ht := premium_prepaid (β:=p 0) (G:=G) (w:=p 1)
    (J:=children (starCopies 1 d) (.inl 0)) (by rw [copies_active]; exact hd) hp pl
    ((row_mean p R).trans e) l
  rw [copies_active] at ht
  have m : A = surviving p R P/P := min_eq_right ((div_le_one hp).mpr l.le)
  rw [m]
  exact (remainder_bill hd hp pl z l).trans (inverse_feasible w (star_prepaid t hp pl w e ht))

end FormalResearch.Discrete.Paths.Fan
