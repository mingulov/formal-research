import FormalResearch.Quantum.SixPolar

/-!
# Uniform score bound and a quantitative interior remainder

No parameter is divided out at the endpoints. Strict interior
equality forces both profiles to saturate the smooth envelope.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {l r : Offset} {t s : ℝ}

def Centered (l : Offset) (t : ℝ) :=
  energy l + loss l ≤ width t * (30*l.a+l.b)

theorem Centered.scaled (u : Centered l t) (v : Centered r s) (a : 1/2 ≤ t) (b : t ≤ 1)
    (c : 1/2 ≤ s) (d : s ≤ 1) (p : l.Positive) (q : r.Positive) :
    width s^2*loss l + width t^2*loss r ≤
      2*width t*width s*(width s*tax l s + width t*tax r t - score l r) := by
  have x : 0 ≤ width t := mul_nonneg (by linarith) (sub_nonneg.mpr b)
  have y : 0 ≤ width s := mul_nonneg (by linarith) (sub_nonneg.mpr d)
  have j := mul_nonneg (mul_nonneg x y) (mul_nonneg y (mul_nonneg (sub_nonneg.mpr c) p.b))
  have k := mul_nonneg (mul_nonneg x y) (mul_nonneg x (mul_nonneg (sub_nonneg.mpr a) q.b))
  unfold Centered at u v
  unfold tax
  linarith only [score_cs l r (width t) (width s),j,k,
    mul_le_mul_of_nonneg_left u (sq_nonneg (width s)),
    mul_le_mul_of_nonneg_left v (sq_nonneg (width t))]

theorem Centered.bound (u : Centered l t) (v : Centered r s) (a : 1/2 ≤ t) (b : t ≤ 1)
    (c : 1/2 ≤ s) (d : s ≤ 1) (p : l.Positive) (q : r.Positive) :
    (spread l t).inner (spread r s) ≤ h (t*s) := by
  rw [← sub_nonneg,spread_inner]
  have x : 0 ≤ width t := mul_nonneg (by linarith) (sub_nonneg.mpr b)
  have y : 0 ≤ width s := mul_nonneg (by linarith) (sub_nonneg.mpr d)
  rcases x.eq_or_lt with e|e
  · have f := energy_zero (l := l) (by unfold Centered at u; rw [← e] at u; linarith [loss_nn l])
    rw [f,← e]
    simp [score,tax]
  rcases y.eq_or_lt with f|f
  · have g := energy_zero (l := r) (by unfold Centered at v; rw [← f] at v; linarith [loss_nn r])
    rw [g,← f]
    simp [score,tax]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*width t*width s by positivity)
  exact le_trans (add_nonneg (mul_nonneg (sq_nonneg _) (loss_nn _))
    (mul_nonneg (sq_nonneg _) (loss_nn _))) (u.scaled v a b c d p q)

theorem Centered.saturated (u : Centered l t) (v : Centered r s) (a : 1/2 ≤ t) (b : t < 1)
    (c : 1/2 ≤ s) (d : s < 1) (p : l.Positive) (q : r.Positive)
    (eq : (spread l t).inner (spread r s) = h (t*s)) :
    l.a = 0 ∧ l.b = 0 ∧ r.a = 0 ∧ r.b = 0 := by
  have i := u.scaled v a b.le c d.le p q
  rw [← spread_inner,eq,sub_self,mul_zero] at i
  have x : 0 < width t := mul_pos (by linarith) (sub_pos.mpr b)
  have y : 0 < width s := mul_pos (by linarith) (sub_pos.mpr d)
  have f : loss l = 0 := le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith only [i,mul_nonneg (sq_nonneg (width t)) (loss_nn r)]) (sq_pos_of_pos y)) (loss_nn l)
  have g : loss r = 0 := le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith only [i,mul_nonneg (sq_nonneg (width s)) (loss_nn l)]) (sq_pos_of_pos x)) (loss_nn r)
  exact ⟨(loss_zero f).1,(loss_zero f).2,loss_zero g⟩

end FormalResearch.Quantum.Renyi.Lower.Six
