import FormalResearch.Quantum.Packed
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section
namespace FormalResearch.Quantum.Packed

variable {a z : ℕ → ℕ} {n m : ℕ}

/-- The original table as a complex Hermitian matrix after checking. -/
def table (n : ℕ) (a : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (signed a i j : ℂ)

def trial (n : ℕ) (z : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (factor z i j : ℂ)

def remainder (n m : ℕ) (a z : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((err n m a z i j + if i = j then (slack:ℤ) else 0 : ℤ) : ℂ)

theorem table_hermitian (h : check n m a z = true) : (table n a).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [table,of_apply,star_intCast,check_symmetric h j.isLt i.isLt]

theorem remainder_eq (n m : ℕ) (a z : ℕ → ℕ) :
    remainder n m a z + trial n z * (trial n z)ᴴ =
      (scale : ℝ) • (table n a - (m:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  ext i j : 1
  simp only [remainder,trial,table,of_apply,Matrix.add_apply,Matrix.mul_apply,conjTranspose_apply,
    star_intCast,Matrix.smul_apply,Matrix.sub_apply,one_apply,smul_eq_mul,Complex.real_smul,
    err,shifted,Fin.val_inj]
  split <;> simp only [sub_add_cancel,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_zero,Int.cast_sum,Complex.ofReal_natCast] <;> ring

theorem remainder_hermitian (h : check n m a z = true) :
    (remainder n m a z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  have swap : (∑ k : Fin n, factor z j k * factor z i k) =
      (∑ k : Fin n, factor z i k * factor z j k) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [remainder,of_apply,star_intCast,err,shifted,
    check_symmetric h j.isLt i.isLt,swap,Fin.val_inj,eq_comm (a := j)]

theorem remainder_near (h : check n m a z = true) (hn : 2 ≤ n) (hN : n ≤ 144)
    (i j : Fin n) : ‖remainder n m a z i j - (if i = j then (slack:ℂ) else 0)‖ ≤
      (tolerance : ℝ) := by
  have bd := check_error h hn hN i.isLt j.isLt
  have eq : remainder n m a z i j - (if i = j then (slack:ℂ) else 0) =
      (err n m a z i j : ℂ) := by
    simp only [remainder,of_apply,Int.cast_add,apply_ite Int.cast,Int.cast_natCast,
      Int.cast_zero,add_sub_cancel_right]
  rw [eq,Complex.norm_intCast]
  exact_mod_cast abs_le.mpr bd

theorem remainder_pos (h : check n m a z = true) (hn : 2 ≤ n) (hN : n ≤ 144) :
    (remainder n m a z).PosDef := by
  let A := remainder n m a z
  have hA := remainder_hermitian h
  apply hA.posDef_iff_eigenvalues_pos.mpr
  intro i
  have eig : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i : ℂ) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin']
    exact spectrum.algebraMap_mem ℂ (hA.eigenvalues_mem_spectrum_real i)
  obtain ⟨k,hk⟩ := eigenvalue_mem_ball eig
  rw [Metric.mem_closedBall,dist_eq_norm] at hk
  have row : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ ≤ (n:ℝ)*tolerance := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (tolerance:ℝ) ?_) ?_
    · intro j hj
      simpa only [if_neg (Finset.mem_erase.mp hj).1.symm,sub_zero] using
        remainder_near h hn hN k j
    · have l : (Finset.univ.erase k).card ≤ n := by
        simp
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (Nat.cast_nonneg _)
  have diag : ‖A k k - (slack:ℂ)‖ ≤ (tolerance:ℝ) := by
    simpa only [if_true] using remainder_near h hn hN k k
  have near := dist_triangle (hA.eigenvalues i : ℂ) (A k k) (slack:ℂ)
  simp only [dist_eq_norm] at near
  have near := near.trans (add_le_add (hk.trans row) diag)
  have re := (Complex.abs_re_le_norm _).trans near
  rw [Complex.sub_re,Complex.ofReal_re,Complex.natCast_re] at re
  have strict : (n:ℝ)*tolerance + tolerance < (slack:ℝ) := by
    have le : (n:ℝ) ≤ 144 := by exact_mod_cast hN
    unfold tolerance slack
    norm_num
    linarith
  linarith [(abs_le.mp re).1]

theorem checked_posdef (h : check n m a z = true) (hn : 2 ≤ n) (hN : n ≤ 144) :
    (table n a - (m:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have sum := (remainder_pos h hn hN).add_posSemidef
    (posSemidef_self_mul_conjTranspose (trial n z))
  rw [remainder_eq] at sum
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have result := sum.smul (inv_pos.mpr hs)
  rwa [inv_smul_smul₀ hs.ne'] at result

theorem checked_psd (h : check n m a z = true) (hn : 2 ≤ n) (hN : n ≤ 144) :
    (table n a).PosSemidef := by
  have h₀ : (0:ℂ) ≤ (m:ℂ) := Nat.cast_nonneg _
  have g := (checked_posdef h hn hN).add_posSemidef (PosSemidef.one.smul h₀)
  rw [sub_add_cancel] at g
  exact g.posSemidef


end FormalResearch.Quantum.Packed
