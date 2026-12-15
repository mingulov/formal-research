import FormalResearch.Discrete.FanSliceWide

/-!
# Integer gap bounds for the one-hole family

For a given increment the unclipped ratio decreases with starting
degree. All larger increments can be controlled at once after
the first possible starting degree is fixed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}
variable {t r : ℕ}

def rungRatio (n : ℝ) (D h : ℕ) :=
  (1+(n-1)*widthQ n^D)/(1+(n-1)*widthQ n^(D+h))

theorem rung_bound (v : 2 ≤ n) (D h : ℕ) :
    widthBound n D / widthBound n (D+h) ≤ rungRatio n D h := by
  have l : 1 ≤ n := by linarith
  have a := sub_nonneg.mpr l
  obtain ⟨t,u,g⟩ := width_range l
  have p : 0 < widthTop n := zero_lt_one.trans_le g
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one t u.le (Nat.le_add_right D h)) a
  rw [widthBound,widthBound,rungRatio]
  rcases le_total (widthTop n) (1+(n-1)*widthQ n^(D+h)) with z|z
  · rw [min_eq_left z,min_eq_left (z.trans (add_le_add_right b _)),div_self p.ne']
    exact (one_le_div (by positivity)).mpr (add_le_add_right b _)
  rw [min_eq_right z]
  exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)

theorem rung_order (v : 2 ≤ n) (b : t ≤ D) (h : ℕ) :
    rungRatio n D h ≤ rungRatio n t h := by
  have l : 1 ≤ n := by linarith
  have a := sub_nonneg.mpr l
  obtain ⟨p,u,_⟩ := width_range l
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p u.le b) a
  have r := mul_le_mul_of_nonneg_right g
    (sub_nonneg.mpr (pow_le_one₀ p u.le (n:=h)))
  rw [rungRatio,rungRatio,div_le_div_iff₀ (by positivity) (by positivity),
    pow_add,pow_add]
  linarith only [r]

theorem rung_short (v : 2 ≤ n) (u : h ≤ j) (D : ℕ) :
    widthBound n D / widthBound n (D+h) ≤ 1/widthQ n^j := by
  have l : 1 ≤ n := by linarith
  have a := sub_nonneg.mpr l
  have p := (width_log v).1
  have g := (width_range l).2.1.le
  have r := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le g u)
    (show 0 ≤ (n-1)*widthQ n^D by positivity)
  refine (rung_bound v D h).trans ?_
  rw [rungRatio,div_le_div_iff₀ (by positivity) (by positivity),pow_add]
  linarith only [r,pow_le_one₀ p.le g (n:=j)]

theorem rung_drop (z : 0 ≤ q) (l : 2*q ≤ 1) (u : 1 ≤ j) (g : j ≤ h) :
    (h:ℝ)*q^h ≤ (j:ℝ)*q^j := by
  induction h, g using Nat.le_induction with
  | base => exact le_rfl
  | succ h e ih =>
    have k : ((h:ℝ)+1)*q ≤ h := by
      have t : 1 ≤ (h:ℝ) := by exact_mod_cast u.trans e
      linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (h:ℝ)+1),t]
    rw [Nat.cast_succ,pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right k (pow_nonneg z _)).trans ih

theorem rung_long (v : 2 ≤ n) (b : t*h ≤ D) (l : 2*widthQ n^t ≤ 1)
    (u : 1 ≤ j) (g : j ≤ h) :
    widthBound n D / widthBound n (D+h) - 1 ≤
      j * ((n-1)*widthQ n^(t*j)) * (1-widthQ n) := by
  have a : 1 ≤ n := by linarith
  obtain ⟨p,w,_⟩ := width_range a
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p w.le b)
    (Nat.cast_nonneg h : 0 ≤ (h:ℝ))
  have r := rung_drop (pow_nonneg p _) l u g
  rw [← pow_mul,← pow_mul] at r
  refine (slice_hole_upper v D h).trans ?_
  have x := mul_le_mul_of_nonneg_right (f.trans r)
    (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr w.le))
  linarith only [x]

end FormalResearch.Discrete.Paths.Fan
