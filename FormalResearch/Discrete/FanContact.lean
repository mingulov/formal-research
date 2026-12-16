import FormalResearch.Discrete.FanDense

/-!
# The bounded-interval contact point

The tangent to x^d passes through (1/B,1/B). The unique point of
contact lies strictly between zero and one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def touch (d : ℕ) (B u : ℝ) := d*u^(d-1)-((d:ℝ)-1)*B*u^d

def Contact (d : ℕ) (B u : ℝ) := 0 < u ∧ u < 1 ∧ touch d B u = 1

theorem contact_exists (hd : 2 ≤ d) (pl : P < 1) : ∃ u, Contact d P u := by
  have g : Continuous (touch d P) := by unfold touch; fun_prop
  have a : touch d P 0 < 1 := by
    simp [touch,zero_pow (by omega : d-1 ≠ 0),zero_pow (by omega : d ≠ 0)]
  have b : 1 < touch d P 1 := by
    have q := mul_pos
      (sub_pos.mpr (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)) (sub_pos.mpr pl)
    unfold touch
    rw [one_pow,one_pow]
    linarith
  obtain ⟨u,i,t⟩ := intermediate_value_Ioo zero_le_one g.continuousOn ⟨a,b⟩
  exact ⟨u,i.1,i.2,t⟩

theorem contact_strict (hd : 2 ≤ d) (pl : P < 1) (hx : 0 < x) (h : x < y) (hy : y < 1) :
    touch d P x < touch d P y := by
  have p := hx.trans h
  have q := power_mix (div_pos hx p).le (Nat.sub_le d 1)
  have f : (x/y)^d*y^d = x^d := by rw [div_pow,div_mul_cancel₀ _ (by positivity)]
  have e : y^d = y^(d-1)*y := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have g : (x/y)^(d-1)*y^d = x^(d-1)*y := by
    rw [e,← mul_assoc,div_pow,div_mul_cancel₀ _ (by positivity)]
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at q
  have z : ((d:ℝ)-1)*(y^d-x^d) ≤ d*(y^(d-1)-x^(d-1))*y := by
    have a := mul_le_mul_of_nonneg_right q (pow_nonneg p.le d)
    rw [mul_assoc,mul_assoc,sub_mul,sub_mul ((x/y)^d) 1,g,f] at a
    linarith only [a,congrArg (fun r : ℝ => d*r) e]
  have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have t := mul_lt_of_lt_one_right (mul_pos (sub_pos.mpr dp)
    (sub_pos.mpr (pow_lt_pow_left₀ h hx.le (by omega : d ≠ 0)))) pl
  have u := mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg d)
    (sub_nonneg.mpr (pow_le_pow_left₀ hx.le h.le (d-1)))) hy.le
  unfold touch
  linarith only [t,z,u]

theorem contact_unique (hd : 2 ≤ d) (pl : P < 1) {u v : ℝ}
    (hu : Contact d P u) (hv : Contact d P v) : u=v := by
  rcases lt_trichotomy u v with h|h|h
  · have g := contact_strict hd pl hu.1 h hv.2.1
    rw [hu.2.2,hv.2.2] at g
    exact (lt_irrefl _ g).elim
  · exact h
  have g := contact_strict hd pl hv.1 h hu.2.1
  rw [hu.2.2,hv.2.2] at g
  exact (lt_irrefl _ g).elim

def pointAt (d : ℕ) (P : ℝ) :=
  if g : 2 ≤ d ∧ P < 1 then Classical.choose (contact_exists g.1 g.2) else 0

theorem point_spec (hd : 2 ≤ d) (pl : P < 1) : Contact d P (pointAt d P) := by
  rw [pointAt,dif_pos (show 2 ≤ d ∧ P < 1 from ⟨hd,pl⟩)]
  exact Classical.choose_spec (contact_exists hd pl)

def deficit (d : ℕ) (P : ℝ) := ((d:ℝ)-1)*(1-P)*(pointAt d P)^d

end FormalResearch.Discrete.Paths.Fan
