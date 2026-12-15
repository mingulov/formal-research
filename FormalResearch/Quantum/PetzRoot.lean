import FormalResearch.Quantum.RenyiSupport

/-!
# Finite-dimensional root powers, including singular matrices

Represent the reciprocal order by a positive integer denominator m.
All powers are the existing real spectral functional calculus.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def root (m : ℕ) (A : Sq ι) := value (1/(m:ℝ)) A

def shift (m : ℕ) : ℝ := ((m:ℝ)-1)/2

variable {m : ℕ}

theorem finite_real (ha : A.PosSemidef) : (spectrum ℝ A).Finite := by
  rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact Set.finite_range _

theorem value_positive (ha : A.PosSemidef) (t : ℝ) : (value t A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  exact fun _ hx => Real.rpow_nonneg (spectrum_nonneg_of_nonneg ha.nonneg hx) _

theorem root_positive (ha : A.PosSemidef) (m : ℕ) : (root m A).PosSemidef :=
  value_positive ha _

theorem root_power (ha : A.PosSemidef) (hm : 0 < m) : (root m A)^m = A := by
  rw [root,value,← cfc_pow _ m _ ((finite_real ha).continuousOn _) ha.isHermitian.isSelfAdjoint]
  refine Eq.trans (cfc_congr ?_) (cfc_id ℝ A ha.isHermitian.isSelfAdjoint)
  intro x hx
  have n : 0 ≤ x := spectrum_nonneg_of_nonneg ha.nonneg hx
  change (x^(1/(m:ℝ)))^m = x
  rw [← Real.rpow_mul_natCast n,div_mul_cancel₀ _ (by positivity),Real.rpow_one]

theorem value_power (ha : A.PosSemidef) (m : ℕ) (t : ℝ) :
    value t (A^m) = value ((m:ℝ)*t) A := by
  have f := finite_real ha
  have g : ( (fun x : ℝ => x^m) '' spectrum ℝ A).Finite := f.image _
  unfold value
  rw [← cfc_pow_id (R := ℝ) A m ha.isHermitian.isSelfAdjoint,← cfc_comp'
    (fun x : ℝ => x^t) (fun x : ℝ => x^m) A (g.continuousOn _) (f.continuousOn _)
    ha.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  exact (Real.rpow_natCast_mul (spectrum_nonneg_of_nonneg ha.nonneg hx) m t).symm

theorem power_root (ha : A.PosSemidef) (hm : 0 < m) : root m (A^m) = A := by
  rw [root,value_power ha,show (m:ℝ)*(1/(m:ℝ)) = 1 by field_simp]
  simp only [value,Real.rpow_one,cfc_id' ℝ A ha.isHermitian.isSelfAdjoint]

theorem shift_power (ha : A.PosSemidef) (hm : 0 < m) :
    value (shift m) A * A * value (shift m) A = A^m := by
  let f (x : ℝ) := x^shift m
  have h := finite_real ha
  have e : cfc (fun x : ℝ => f x * x * f x) A = A^m := by
    refine Eq.trans (cfc_congr ?_) (cfc_pow_id (R := ℝ) A m ha.isHermitian.isSelfAdjoint)
    intro x hx
    have n : 0 ≤ x := spectrum_nonneg_of_nonneg ha.nonneg hx
    rcases n.eq_or_lt with r|r
    · simp [← r,zero_pow hm.ne']
    change x^shift m*x*x^shift m = x^m
    rw [show x^shift m*x=x^(shift m+1) by rw [Real.rpow_add r,Real.rpow_one],
      ← Real.rpow_add r,show shift m+1+shift m=(m:ℝ) by unfold shift; ring,
      Real.rpow_natCast]
  rw [cfc_mul (fun x => f x * x) f A (h.continuousOn _) (h.continuousOn _),
    cfc_mul f (fun x => x) A (h.continuousOn _) (h.continuousOn _),
    cfc_id' ℝ A ha.isHermitian.isSelfAdjoint] at e
  exact e

theorem inverse_shift (ha : A.PosSemidef) (hm : 0 < m) :
    value (exponent m) (A^m) = value (-shift m) A := by
  rw [value_power ha]
  congr 1
  unfold exponent shift
  field_simp
  ring


end FormalResearch.Quantum.Renyi.Petz
