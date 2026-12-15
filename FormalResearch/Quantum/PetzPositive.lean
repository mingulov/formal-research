import FormalResearch.Quantum.PetzRoot

/-!
# Nonzero trace powers on real spectral support

A normalized sum cannot vanish. All denominator powers are strictly
positive without imposing full rank on either branch or its marginal.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ}

theorem root_zero (hm : 0 < m) : root m (0 : Sq ι) = 0 := by
  rw [root,value,cfc_apply_zero,Real.zero_rpow (by positivity : 1/(m:ℝ) ≠ 0),map_zero]

omit [DecidableEq ι] in
theorem nonzero_trace (ha : A.PosSemidef) (nz : A ≠ 0) : 0 < A.trace.re := by
  have t := ha.trace_nonneg
  have no : A.trace ≠ 0 := fun h => nz (ha.trace_eq_zero_iff.mp h)
  exact (Complex.pos_iff.mp (lt_of_le_of_ne t (Ne.symm no))).1

theorem positive_power (ha : A.PosSemidef) (nz : A ≠ 0) (hm : 0 < m) :
    0 < (A^m).trace.re := by
  apply nonzero_trace (ha.pow m)
  intro e
  have f := power_root ha hm
  rw [e,root_zero hm] at f
  exact nz f.symm

theorem root_sum_ne (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (hm : 0 < m) : root m P + root m Q ≠ 0 := by
  intro e
  have a := (root_positive hp m).nonneg
  have b := (root_positive hq m).nonneg
  have p := le_antisymm ((le_add_of_nonneg_right b).trans e.le) a
  have q := le_antisymm ((le_add_of_nonneg_left a).trans e.le) b
  have i := root_power hp hm
  have j := root_power hq hm
  rw [p,zero_pow hm.ne'] at i
  rw [q,zero_pow hm.ne'] at j
  rw [← i,← j] at tp
  norm_num at tp

omit [DecidableEq ι] in
theorem trace_real (h : 0 ≤ (A.trace)) : (A.trace.re:ℂ) = A.trace := by
  apply Complex.ext
  · simp
  · exact (Complex.nonneg_iff.mp h).2


end FormalResearch.Quantum.Renyi.Petz
