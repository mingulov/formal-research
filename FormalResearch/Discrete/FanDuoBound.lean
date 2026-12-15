import FormalResearch.Discrete.FanDuoRow

/-!
# A strict sparse-boundary comparison for every two-letter law

For an interior low ratio the positive-density floor is strictly
above its sparse boundary. At either endpoint there is no jump.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

def duoCurve (d : ℕ) (q : ℝ) := 1-q+q^d

def duoRatio (d k : ℕ) (q : ℝ) := duoCurve d q / duoCurve k q

theorem duo_pos (d : ℕ) (n : 0 ≤ q) (l : q ≤ 1) : 0 < duoCurve d q := by
  rcases l.eq_or_lt with y|y
  · simp [duoCurve,y]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr y) (pow_nonneg n d)

theorem duo_powers (g : d < k) (p : 0 < q) (l : q < 1) : q^k < q^d := by
  rw [← Nat.add_sub_cancel' g.le,pow_add]
  exact mul_lt_of_lt_one_right (pow_pos p _) (pow_lt_one₀ p.le l (by omega))

theorem duo_above_one (hk : d < k) (p : 0 < q) (l : q < 1) : 1 < duoRatio d k q :=
  (one_lt_div (duo_pos k p.le l.le)).mpr (add_lt_add_right (duo_powers hk p l) _)

theorem duo_premium (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (x : 0 < q) (y : q < 1) :
    duoCurve d q < orValue d P q := by
  let a := universalShare P q
  obtain ⟨z,l,e⟩ := share_spec hp pl x.le y.le
  have b : a/P = 1-(1-a)*q := by
    rw [div_eq_iff hp.ne']
    linarith only [e]
  have u : a ≤ P := le_trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr l) (mul_nonneg hp.le x.le))) e.le
  have m : q^d < q := by simpa using duo_powers (by omega : 1 < d) x y
  rw [orValue,if_pos hd,duoCurve]
  refine lt_min (by linarith) ?_
  change _ < a/P + min (q^d) ((1-a)/P * q^d)
  rw [b,add_min]
  apply lt_min
  · have v : 0 < a := div_pos (sub_pos.mpr (mul_lt_of_lt_one_right hp y))
      (sub_pos.mpr ((mul_le_of_le_one_right hp.le y.le).trans_lt pl))
    linarith only [mul_pos v x]
  have v := sub_pos.mpr (u.trans_lt pl)
  have w : 1-a < (1-a)/P :=
    (lt_div_iff₀ hp).mpr (mul_lt_of_lt_one_right v pl)
  linarith only [mul_lt_mul_of_pos_right w (pow_pos x d),mul_le_mul_of_nonneg_left m.le z]

theorem duo_strict (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ starContrast p R d k < duoRatio d k q := by
  obtain ⟨i,g⟩ := duo_row e t
  let v := tagRatio p R P i
  have m : starMass d p R - starMass k p R ≤ v^d-v^k := duo_drop hd hk hp pl e g
  have a := hd.trans hk.le
  have f := (single_price a hp pl e).1
  rw [contrast_retained hd a hp pl e]
  by_cases b : starMass d p R ≤ starMass k p R
  · exact ⟨1/2,by norm_num,by norm_num,((div_le_one f).mpr b).trans_lt
      (duo_above_one hk (by norm_num) (by norm_num))⟩
  have z : 0 < v := by
    refine lt_of_le_of_ne (wide_nonneg p R hp _) ?_
    intro h
    rw [← h,zero_pow (by omega : d ≠ 0),zero_pow (by omega : k ≠ 0)] at m
    exact b (by linarith)
  have l : v < 1 := by
    refine lt_of_le_of_ne (min_le_left _ _) ?_
    intro h
    rw [h,one_pow,one_pow] at m
    exact b (by linarith)
  have r : duoCurve k v < starMass k p R :=
    (duo_premium a hp pl z l).trans_le (duo_floor a hp pl e g)
  refine ⟨v,z,l,?_⟩
  rw [duoRatio,div_lt_div_iff₀ f (duo_pos k z.le l.le)]
  have w := mul_lt_mul_of_pos_left r (sub_pos.mpr (duo_powers hk z l))
  have o := mul_le_mul_of_nonneg_right m (duo_pos k z.le l.le).le
  unfold duoCurve at w o ⊢
  linarith only [w,o]

end FormalResearch.Discrete.Paths.Fan
