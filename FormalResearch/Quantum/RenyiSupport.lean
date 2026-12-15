import FormalResearch.Quantum.QuarticBEC

/-!
# Recovering an erasure observable on the support

Normalization by negative powers does not lose equality information.
The two opposite powers compose to the support projection, which
fixes the contrast on both sides. A separate inverse at exponent −1
supplies a canonical ternary observable for commute-and-cubic pairs.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem value_hermitian (t : ℝ) (A : Sq ι) : (value t A).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)

theorem value_self (t : ℝ) (A : Sq ι) : Commute (value t A) A :=
  (Commute.refl A).cfc_real _

theorem support_recover (ha : A.PosSemidef) (t : ℝ) :
    A * (value t A * value (-t) A) = A := by
  have fin : (spectrum ℝ A).Finite := by
    rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  let f (x : ℝ) := x ^ t
  let g (x : ℝ) := x ^ (-t)
  have e : cfc (fun x : ℝ => x * (f x * g x)) A = A := by
    refine Eq.trans (cfc_congr ?_) (cfc_id ℝ A ha.isHermitian.isSelfAdjoint)
    intro x hx
    have nn : 0 ≤ x := spectrum_nonneg_of_nonneg ha.nonneg hx
    rcases nn.eq_or_lt with z|p
    · simp [← z]
    change x * (x^t*x^(-t)) = x
    rw [← Real.rpow_add p,add_neg_cancel,Real.rpow_zero,mul_one]
  rw [cfc_mul (fun x => x) (fun x => f x * g x) A (fin.continuousOn _) (fin.continuousOn _),
    cfc_id' ℝ A ha.isHermitian.isSelfAdjoint,cfc_mul f g A (fin.continuousOn _)
      (fin.continuousOn _)] at e
  exact e

theorem contrast_recover {U : Sq ι} (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (e : A*U = A) : B*U = B := by
  have z := contrast_kernel hp hn (K := U-1) (by rw [Matrix.mul_sub,e,Matrix.mul_one,sub_self])
  rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at z

theorem undo (ha : A.PosSemidef) (hb : B.IsHermitian) (hp : (A+B).PosSemidef)
    (hn : (A-B).PosSemidef) (t : ℝ) :
    value (-t) A * (value t A * B * value t A) * value (-t) A = B := by
  have e := contrast_recover hp hn (support_recover ha t)
  have f := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_mul,hb.eq,(value_hermitian _ _).eq,
    (value_hermitian _ _).eq] at f
  simp only [Matrix.mul_assoc] at f ⊢
  rw [e,f]

theorem total_recover (ha : A.PosSemidef) (t : ℝ) :
    value (-t) A * (value t A * A * value t A) * value (-t) A = A := by
  have e := support_recover ha t
  have f := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_mul,ha.isHermitian.eq,(value_hermitian _ _).eq,
    (value_hermitian _ _).eq] at f
  simp only [Matrix.mul_assoc] at f ⊢
  rw [e,f]

def Cubic (A B : Sq ι) := Commute A B ∧ B^3 = A^2 * B

theorem pseudo (ha : A.PosSemidef) :
    let U := value (-1) A
    A*U*A = A ∧ U*A*U = U := by
  have fin : (spectrum ℝ A).Finite := by
    rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  let f (x : ℝ) := x ^ (-1:ℝ)
  have e : cfc (fun x => x * f x * x) A = A := by
    refine Eq.trans (cfc_congr ?_) (cfc_id ℝ A ha.isHermitian.isSelfAdjoint)
    intro x _
    simp only [f,Real.rpow_neg_one,id]
    by_cases h : x = 0 <;> simp [h]
  have g : cfc (fun x => f x * x * f x) A = cfc f A := by
    apply cfc_congr
    intro x _
    simp only [f,Real.rpow_neg_one]
    by_cases h : x = 0 <;> simp [h]
  rw [cfc_mul (fun x => x * f x) (fun x => x) A (fin.continuousOn _) (fin.continuousOn _),
    cfc_mul (fun x => x) f A (fin.continuousOn _) (fin.continuousOn _),
    cfc_id' ℝ A ha.isHermitian.isSelfAdjoint] at e
  rw [cfc_mul (fun x => f x * x) f A (fin.continuousOn _) (fin.continuousOn _),
    cfc_mul f (fun x => x) A (fin.continuousOn _) (fin.continuousOn _),
    cfc_id' ℝ A ha.isHermitian.isSelfAdjoint] at g
  exact ⟨e,g⟩

theorem to_ternary (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) (h : Cubic A B) : QuantumErasure A B := by
  let U := value (-1) A
  have ua : Commute U A := value_self _ _
  have ub : Commute U B := h.1.cfc_real _
  have au : A*U*A = A := (pseudo ha).1
  have uu : U*A*U = U := (pseudo ha).2
  have e : U^3 * A^2 = U := by
    have q : U*U*A = U := by rw [Matrix.mul_assoc,ua.eq,← Matrix.mul_assoc,uu]
    calc
      _ = U*(U*U*A)*A := by simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
      _ = _ := by rw [q,q]
  have hu : U.IsHermitian := value_hermitian _ _
  refine ⟨U*B,?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,hu.eq,hb.eq,ub.eq]
  · have t : (U*B)^3 = U*B := by
      rw [ub.mul_pow,h.2,← Matrix.mul_assoc,e]
    simpa only [pow_succ,pow_zero,Matrix.one_mul] using t
  · have e := contrast_recover hp hn (U := A*U) (by rw [ua.symm.eq,← Matrix.mul_assoc,au])
    rw [← Matrix.mul_assoc,(h.1.mul_left ub).eq]
    exact e

end FormalResearch.Quantum.Renyi
