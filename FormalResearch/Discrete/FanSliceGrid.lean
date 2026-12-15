import FormalResearch.Discrete.FanSliceTable

/-!
# The first feasible change and all larger gaps

A degree increment of j+1 forces at least j times the preceding
grid distance in additional starting degree.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}

def sliceStart (d k : ℕ) := (d-1)/(k-d)+1

def sliceGrid (d k e : ℕ) := (k-d)*(e-1) < d ∧ d ≤ (k-d)*e

theorem slice_grid (hd : 0 < d) (hk : d < k) : sliceGrid d k (sliceStart d k) := by
  have a := Nat.mul_div_le (d-1) (k-d)
  have b := Nat.lt_mul_div_succ (d-1) (by omega : 0 < k-d)
  unfold sliceGrid sliceStart
  rw [Nat.add_sub_cancel]
  omega

theorem slice_next (hk : d < k) (z : sliceGrid d k e) : d*(e+1) ≤ k*e := by
  have t := z.2
  rw [Nat.sub_mul] at t
  rw [Nat.mul_succ]
  have g := Nat.mul_le_mul_right e hk.le
  omega

theorem slice_lattice (_hk : d < k) (z : sliceGrid d k e) (he : 0 < e)
    (rate : d*(D+(j+1)) ≤ k*D) :
    e+(e-1)*j ≤ D := by
  have t := Nat.mul_lt_mul_of_pos_right z.1 (show 0 < j+1 by omega)
  have a : d*(j+1) ≤ (k-d)*D := by
    rw [Nat.sub_mul]
    rw [Nat.mul_add] at rate
    omega
  have v := t.trans_le a
  rw [Nat.mul_assoc] at v
  have u := Nat.lt_of_mul_lt_mul_left v
  rw [Nat.mul_succ] at u
  omega

theorem slice_decay (n : 0 ≤ q) (l : 2*q ≤ 1) (g : 1 ≤ j) :
    ((j:ℝ)+1)*q^j ≤ 2*q := by
  induction j, g using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [Nat.cast_succ,pow_succ]
    have f : ((j:ℝ)+1+1)*q ≤ j+1 := by
      linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ (j:ℝ)+1+1 by positivity),
        (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    rw [mul_comm (q^j) q,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right f (pow_nonneg n _)).trans ih

theorem slice_hole_upper (v : 2 ≤ n) (D j : ℕ) :
    widthBound n D / widthBound n (D+j) - 1 ≤ (n-1)*widthQ n^D * (j*(1-widthQ n)) := by
  have l : 1 ≤ n := by linarith
  obtain ⟨t,u,_⟩ := width_range l
  have g := zero_lt_one.trans_le (widthBound_one l (D+j))
  have r := (at_least_one_trial j t u.le).2
  have a : 0 ≤ (n-1)*widthQ n^D := mul_nonneg (sub_nonneg.mpr l) (pow_nonneg t D)
  have f := mul_le_mul_of_nonneg_left r a
  have b : 0 ≤ (n-1)*widthQ n^D*(j*(1-widthQ n)) :=
    mul_nonneg a (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr u.le))
  rw [sub_le_iff_le_add,div_le_iff₀ g,add_mul,one_mul]
  refine le_trans ?_ (add_le_add_left (le_mul_of_one_le_right b (widthBound_one l (D+j))) _)
  unfold widthBound
  rcases le_total (widthTop n) (1+(n-1)*widthQ n^(D+j)) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left b)
  rw [min_eq_right h,pow_add]
  exact (min_le_right _ _).trans (by linarith only [f])

end FormalResearch.Discrete.Paths.Fan
