import FormalResearch.Quantum.PetzLower
import FormalResearch.Quantum.LowerSixRect

/-!
# Erasure sectors survive powers, roots and rescaling

For m>0 the support of a positive mth root is the original support.
Orthogonal sums therefore split before and after the power map.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {u : ℝ} {C : Sq ι}

theorem root_support (ha : A.PosSemidef) (hm : 0 < m) :
    root m A = value (1/(m:ℝ)-1) A * A := by
  let f (x : ℝ) := x ^ (1/(m:ℝ)-1)
  have g : root m A = cfc (fun x : ℝ => f x * x) A := by
    apply cfc_congr
    intro x hx
    dsimp only
    have n : 0 ≤ x := spectrum_nonneg_of_nonneg ha.nonneg hx
    rcases n.eq_or_lt with q|q
    · rw [← q,Real.zero_rpow (by positivity : 1/(m:ℝ) ≠ 0),mul_zero]
    · unfold f
      rw [← Real.rpow_add_one q.ne']
      simp
  rw [g,cfc_mul f (fun x => x) A ((finite_real ha).continuousOn _) ((finite_real ha).continuousOn _),
    cfc_id' ℝ A ha.isHermitian.isSelfAdjoint]
  rfl

theorem orth_root (ha : A.PosSemidef) (hb : B.PosSemidef) (e : A*B=0) (hm : 0 < m) :
    root m A * root m B = 0 := by
  rw [root_support ha hm,root_support hb hm,(value_self _ B).eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc A B,e,Matrix.zero_mul,Matrix.mul_zero]

theorem sum_root (ha : A.PosSemidef) (hb : B.PosSemidef) (e : A*B=0) (hm : 0 < m) :
    root m (A+B) = root m A + root m B := by
  have a := root_positive ha m
  have b := root_positive hb m
  have g := orth_root ha hb e hm
  have f := power_root (a.add b) hm
  rw [Lower.Six.orth_power g (perp_reverse a.isHermitian b.isHermitian g) hm,
    root_power ha hm,root_power hb hm] at f
  exact f

theorem orth_pow (e : A*B=0) (hm : 0 < m) : A^m * B^m = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ,pow_succ' B,Matrix.mul_assoc,← Matrix.mul_assoc A B,e,Matrix.zero_mul,
    Matrix.mul_zero]

theorem erasure_root (e : ErasureExperiment P Q) (hm : 0 < m) :
    ErasureExperiment (root m P) (root m Q) := by
  obtain ⟨A,B,C,⟨a,b,c,p,q,r⟩,rfl,rfl⟩ := e
  exact ⟨root m A,root m B,root m C,⟨root_positive a _,root_positive b _,root_positive c _,
    orth_root a b p hm,orth_root a c q hm,orth_root b c r hm⟩,sum_root a c q hm,sum_root b c r hm⟩

theorem erasure_pow (e : ErasureExperiment P Q) (hm : 0 < m) :
    ErasureExperiment (P^m) (Q^m) := by
  obtain ⟨A,B,C,⟨a,b,c,p,q,r⟩,rfl,rfl⟩ := e
  exact ⟨A^m,B^m,C^m,⟨a.pow _,b.pow _,c.pow _,orth_pow p hm,orth_pow q hm,orth_pow r hm⟩,
    Lower.Six.orth_power q (perp_reverse a.isHermitian c.isHermitian q) hm,
    Lower.Six.orth_power r (perp_reverse b.isHermitian c.isHermitian r) hm⟩

omit [DecidableEq ι] in
theorem erasure_scale (e : ErasureExperiment P Q) (hu : 0 ≤ u) :
    ErasureExperiment (u • P) (u • Q) := by
  obtain ⟨A,B,C,⟨a,b,c,p,q,r⟩,rfl,rfl⟩ := e
  exact ⟨u • A,u • B,u • C,⟨a.smul hu,b.smul hu,c.smul hu,
    by rw [Matrix.smul_mul,Matrix.mul_smul,p,smul_zero,smul_zero],
    by rw [Matrix.smul_mul,Matrix.mul_smul,q,smul_zero,smul_zero],
    by rw [Matrix.smul_mul,Matrix.mul_smul,r,smul_zero,smul_zero]⟩,smul_add _ _ _,smul_add _ _ _⟩


end FormalResearch.Quantum.Renyi.Petz
