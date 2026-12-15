import FormalResearch.Quantum.PetzSmall

/-!
# Order-m binary input costs are strictly ordered

This excludes a zero denominator along the entropy-preserving path,
except at the separately handled full-entropy endpoint.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem z_decreasing (hm : 1 < m) : StrictAntiOn (z m) (Set.Icc 0 (1/2)) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => (m:ℝ)*x^(m-1)*1 +
    (m:ℝ)*(1-x)^(m-1)*(-1)) (convex_Icc 0 (1/2)) (z_cont m).continuousOn
  · intro x _
    exact (((hasDerivAt_id' x).pow m).add (((hasDerivAt_id' x).const_sub 1).pow m)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have e := pow_lt_pow_left₀ (show x < 1-x by linarith [hx.2]) hx.1.le
      (show m-1 ≠ 0 by omega)
    have h : (0:ℝ) < m := by positivity
    linarith [mul_lt_mul_of_pos_left e h]

theorem z_right (m : ℕ) : z m (1/2) = 2/2^m := by
  rw [z,show (1:ℝ)-1/2 = 1/2 by norm_num,div_pow,one_pow]
  ring

theorem conv_range (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2) :
    0 ≤ conv r s ∧ conv r s ≤ 1/2 := by
  have x : 0 ≤ 1-r := by linarith
  have y : 0 ≤ 1-s := by linarith
  unfold conv
  exact ⟨by positivity,by nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]⟩

end FormalResearch.Quantum.Renyi.Petz
