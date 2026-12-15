import FormalResearch.Quantum.SixNear
import FormalResearch.Quantum.SixCenterPositive
import FormalResearch.Quantum.SixBelt
import FormalResearch.Quantum.SixFar

/-!
# One quadratic bound all the way to half entropy

All three real certificates apply to the same matrix portrait. The
loss vanishes only on the union of two commutation loci.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {l r : Offset} {t s : ℝ}

def penalty (l : Offset) (t : ℝ) := l.d * gap5 l (width t)/1000000

theorem Sector.penalty_nn (u : Sector l t) : 0 ≤ penalty l t :=
  div_nonneg (mul_nonneg u.positive.d u.left) (by norm_num)

theorem Sector.center (u : Sector l t) (a : midpoint ≤ t) (b : t ≤ 1) :
    energy l + penalty l t ≤ width t*(30*l.a+2*midpoint*l.b) := by
  have w : 0 ≤ width t := mul_nonneg (middle.pos.le.trans a) (sub_nonneg.mpr b)
  rcases le_total t (3/10) with i|i
  · have g := (u.near middle a i).bound w u.positive middle
    unfold radius at g
    unfold penalty
    linarith
  have e : 0 ≤ radius l (width t) (6/25) := by
    rcases le_total t (11/20) with j|j
    · exact (u.belt i j).bound u.positive w
    · exact (u.far j b).bound u.positive w
  have k : 0 ≤ midpoint-6/25 := by linarith [middle.lo]
  unfold radius at e
  unfold penalty
  linarith only [e,mul_nonneg w (mul_nonneg k u.positive.b)]

def gain (l : Offset) (t s : ℝ) := penalty l t + 2*width t*(s-midpoint)*l.b

theorem Sector.gain_nn (u : Sector l t) (a : midpoint ≤ t) (b : t ≤ 1) (c : midpoint ≤ s) :
    0 ≤ gain l t s := by
  have f := sub_nonneg.mpr c
  have w : 0 ≤ width t := mul_nonneg (middle.pos.le.trans a) (sub_nonneg.mpr b)
  have g := u.positive.b
  exact add_nonneg u.penalty_nn (by positivity)

theorem Sector.scaled (u : Sector l t) (v : Sector r s)
    (a : midpoint ≤ t) (b : t ≤ 1) (c : midpoint ≤ s) (d : s ≤ 1) :
    width s^2*gain l t s + width t^2*gain r s t ≤
      2*width t*width s*(width s*tax l s + width t*tax r t - score l r) := by
  unfold gain tax
  linarith only [score_cs l r (width t) (width s),
    mul_le_mul_of_nonneg_left (u.center a b) (sq_nonneg (width s)),
    mul_le_mul_of_nonneg_left (v.center c d) (sq_nonneg (width t))]

theorem Sector.bound (u : Sector l t) (v : Sector r s)
    (a : midpoint ≤ t) (b : t ≤ 1) (c : midpoint ≤ s) (d : s ≤ 1) :
    (spread l t).inner (spread r s) ≤ h (t*s) := by
  rw [← sub_nonneg,spread_inner]
  have x : 0 ≤ width t := mul_nonneg (middle.pos.le.trans a) (sub_nonneg.mpr b)
  have y : 0 ≤ width s := mul_nonneg (middle.pos.le.trans c) (sub_nonneg.mpr d)
  rcases x.eq_or_lt with e|e
  · have i := u.center a b
    rw [← e] at i
    have f := energy_zero (l := l) (by linarith [u.penalty_nn])
    rw [f,← e]
    simp [score,tax]
  rcases y.eq_or_lt with f|f
  · have i := v.center c d
    rw [← f] at i
    have g := energy_zero (l := r) (by linarith [v.penalty_nn])
    rw [g,← f]
    simp [score,tax]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*width t*width s by positivity)
  exact le_trans (add_nonneg (mul_nonneg (sq_nonneg _) (u.gain_nn a b c))
    (mul_nonneg (sq_nonneg _) (v.gain_nn c d a))) (u.scaled v a b c d)

theorem Sector.tight (u : Sector l t) (v : Sector r s)
    (a : midpoint ≤ t) (b : t < 1) (c : midpoint ≤ s) (d : s < 1)
    (eq : (spread l t).inner (spread r s) = h (t*s)) :
    gain l t s = 0 ∧ gain r s t = 0 := by
  have i := u.scaled v a b.le c d.le
  rw [← spread_inner,eq,sub_self,mul_zero] at i
  have x : 0 < width t := mul_pos (middle.pos.trans_le a) (sub_pos.mpr b)
  have y : 0 < width s := mul_pos (middle.pos.trans_le c) (sub_pos.mpr d)
  have f := u.gain_nn a b.le c
  have g := v.gain_nn c d.le a
  exact ⟨le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith only [i,mul_nonneg (sq_nonneg (width t)) g]) (sq_pos_of_pos y)) f,
    le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith only [i,mul_nonneg (sq_nonneg (width s)) f]) (sq_pos_of_pos x)) g⟩

theorem Sector.strict (u : Sector l t) (a : midpoint ≤ t) (b : t < 1)
    (c : midpoint < s) (eq : gain l t s = 0) : l.b = 0 := by
  have x : 0 < width t := mul_pos (middle.pos.trans_le a) (sub_pos.mpr b)
  have y := sub_pos.mpr c
  unfold gain at eq
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [eq,u.penalty_nn])
    (show 0 < 2*width t*(s-midpoint) by positivity)) u.positive.b

end FormalResearch.Quantum.Renyi.Lower.Six
