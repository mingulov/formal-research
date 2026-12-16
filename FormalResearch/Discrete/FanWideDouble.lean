import FormalResearch.Discrete.FanWideUniversal

/-!
# The two branches of the doubling response

Below the clipping width the price grows as a geometric mean
with factor one half. Above it the answer is the parallel sum.
The two formulas agree at the transition.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {m q u c z a x : ℝ} {d k h : ℕ}

def doubleModel (m : ℝ) (d : ℕ) :=
  let L := loss (d+d)
  if m ≤ L then Real.sqrt (m*L)/2 else m*L/(m+L)

theorem double_contact (p : 0 < m) (t : 0 < c) (hd : 0 < d)
    (o : WideOpt m c d (d+d) q) :
    (m ≤ c⁻¹ → m*q^(d+d) = c) ∧ (c⁻¹ ≤ m → m*q^d = 1) := by
  have z : 0 < (d:ℝ) := by positivity
  have f : (m*q^d)^2 = m*(m*q^(d+d)) := by rw [pow_add]; ring
  have w : m*q^(d+d) ≤ c := by
    have a := o.slope
    rw [Nat.add_sub_cancel,mul_assoc] at a
    exact le_of_mul_le_mul_left a z
  have g : m*q^d = 1 ∨ m*q^(d+d) = c := by
    rcases o.touch with a|a
    · exact Or.inl a
    rw [Nat.add_sub_cancel,mul_assoc] at a
    exact Or.inr (mul_left_cancel₀ z.ne' a)
  constructor
  · intro l
    rcases g with a|a
    · rw [a,one_pow] at f
      rw [← one_div,le_div_iff₀ t] at l
      exact le_antisymm w (le_of_mul_le_mul_left (l.trans_eq f) p)
    exact a
  intro l
  rcases g with a|a
  · exact a
  rw [← one_div,div_le_iff₀ t] at l
  rw [a] at f
  have i : 0 ≤ m*q^d := mul_nonneg p.le (pow_nonneg o.pos.le _)
  have j := mul_le_of_le_one_right i o.bound
  rw [← pow_two,f] at j
  exact le_antisymm o.bound (l.trans j)

theorem double_model (b : 1 ≤ m) (hd : 2 ≤ d) :
    wideModel m d (d+d) = doubleModel m d := by
  let c := retained (d+d)
  let q := wideArg m d (d+d)
  have a : 0 < c := (retained_spec (hd.trans (Nat.le_add_right _ _))).1
  have p := zero_lt_one.trans_le b
  have z := wide_arg b hd (show d < d+d by omega)
  have t : 0 < q := z.pos
  obtain ⟨g,f⟩ := double_contact p a (show 0 < d by omega) z
  change m*q^d/(c+m*q^(d+d)) =
    if m ≤ c⁻¹ then Real.sqrt (m*c⁻¹)/2 else m*c⁻¹/(m+c⁻¹)
  split
  next l =>
    have u : m*q^(d+d) = c := g l
    have i : (m*q^d/c)^2 = m*c⁻¹ := by
      rw [div_pow,mul_pow,← pow_mul,show d*2 = d+d by omega]
      field_simp
      linarith only [u]
    rw [u,← i,Real.sqrt_sq (by positivity)]
    field_simp
    ring
  next l =>
    have i : m*q^d = 1 := f (not_le.mp l).le
    rw [i,pow_add,← mul_assoc,i,one_mul,show q^d = 1/m from (eq_div_iff p.ne').mpr
      (by rw [mul_comm,i])]
    field_simp

end FormalResearch.Discrete.Paths.Fan
