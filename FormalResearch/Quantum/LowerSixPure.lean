import FormalResearch.Quantum.LowerSixExact
import FormalResearch.Quantum.LowerBSC

/-!
# A branch-balance identity for two pure states

For a pair of projectors of equal trace, both weighted traces
coincide for every spectral weight of their sum. For rank one,
this also fixes the common nonzero eigenvalue after normalization.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def PureState (P : Sq ι) := ∃ v : ι → ℂ, P = vecMulVec v (star v)

omit [DecidableEq ι] in
theorem PureState.within (h : PureState P) (X : Sq ι) :
    P*X*P = (P*X).trace • P := by
  obtain ⟨v,rfl⟩ := h
  rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  ext i j
  simp only [vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem PureState.idem (h : PureState P) (e : P.trace = 1) : P*P = P := by
  simpa [e] using h.within 1

theorem spectral_test (ha : A.IsHermitian) (D : Sq ι)
    (diag : diagonal (fun i => (ha.eigenvalues i:ℂ)) * D +
      D * diagonal (fun i => (ha.eigenvalues i:ℂ)) = D)
    (tr : D.trace = 0) (f : ℝ → ℝ) :
    (diagonal (fun i => (f (ha.eigenvalues i):ℂ)) * D).trace = 0 := by
  have g : (diagonal (fun i => (f (ha.eigenvalues i):ℂ)) * D).trace =
      (f (1/2):ℂ)*D.trace := by
    unfold Matrix.trace
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have e := congrArg (fun Z => Z i i) diag
    simp only [Matrix.add_apply,diagonal_mul,mul_diagonal] at e
    simp only [diag_apply,diagonal_mul]
    have k : ((ha.eigenvalues i:ℂ)-1/2)*D i i = 0 := by
      linear_combination e/2
    rcases mul_eq_zero.mp k with a|b
    · have h : ha.eigenvalues i = 1/2 := by
        apply Complex.ofReal_injective
        simpa using sub_eq_zero.mp a
      rw [h]
    · rw [b,mul_zero,mul_zero]
  rw [g,tr,mul_zero]

theorem trace_pair (ha : A.IsHermitian) (t : B.trace = 0) (e : A*B+B*A = B)
    (f : ℝ → ℝ) : (cfc f A * B).trace = 0 := by
  let U : Sq ι := ha.eigenvectorUnitary
  have hu : U*Uᴴ = 1 := Unitary.coe_mul_star_self ha.eigenvectorUnitary
  have uh : Uᴴ*U = 1 := Unitary.coe_star_mul_self ha.eigenvectorUnitary
  let D := Uᴴ*B*U
  have g : D.trace = 0 := by unfold D; rw [trace_mul_cycle,hu,Matrix.one_mul,t]
  let L : Sq ι := diagonal (fun i => (ha.eigenvalues i:ℂ))
  have a : A*U = U*L := eigen_action ha
  have b : Uᴴ*A = L*Uᴴ := by
    calc
      _ = Uᴴ*(A*U)*Uᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hu]; simp
      _ = _ := by rw [a,← Matrix.mul_assoc,uh,Matrix.one_mul]
  have k : L*D+D*L = D := by
    unfold D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← b,Matrix.mul_assoc (Uᴴ*B),← a,
      Matrix.mul_assoc Uᴴ A,Matrix.mul_assoc Uᴴ B,← Matrix.mul_assoc B,
      ← Matrix.mul_assoc Uᴴ (B*A),← Matrix.add_mul,← Matrix.mul_add,e]
  have z := spectral_test ha D k g f
  let F : Sq ι := diagonal (fun i => (f (ha.eigenvalues i):ℂ))
  have w : cfc f A*U = U*F := spectral_action ha f
  have u : cfc f A = U*F*Uᴴ := by rw [← w,Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [u,Matrix.mul_assoc (U*F),Matrix.mul_assoc U,trace_mul_comm U]
  simpa only [D,F,Matrix.mul_assoc] using z


theorem spectral_weights (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (pa : PureState P) (pb : PureState Q) (tp : P.trace = 1) (tq : Q.trace = 1)
    (f : ℝ → ℝ) :
    let Z := cfc f (half P+half Q)
    (Z*Z*P).trace = (Z*Z*Q).trace := by
  let A := half P+half Q
  have ha : A.IsHermitian := ((hp.smul (by norm_num : (0:ℝ) ≤ 1/2)).add
    (hq.smul (by norm_num : (0:ℝ) ≤ 1/2))).isHermitian
  have e : A*(P-Q)+(P-Q)*A = P-Q := by
    unfold A half
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,pa.idem tp,pb.idem tq]
    module
  have z := trace_pair ha (show (P-Q).trace = 0 by rw [trace_sub,tp,tq,sub_self]) e
    (fun x => f x*f x)
  have fin : (spectrum ℝ A).Finite := by
    rw [ha.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  rw [cfc_mul f f A (fin.continuousOn _) (fin.continuousOn _),Matrix.mul_sub,trace_sub,sub_eq_zero] at z
  exact z


omit [DecidableEq ι] in
theorem PureState.normalized (p : PureState P) (Z : Sq ι) :
    (Z*P*Z)*(Z*P*Z) = (Z*Z*P).trace • (Z*P*Z) := by
  calc
    _ = Z * (P*(Z*Z)*P) * Z := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [p.within,trace_mul_comm,Matrix.mul_smul,Matrix.smul_mul]

theorem same_scale (m : ℕ) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (pa : PureState P) (pb : PureState Q) (tp : P.trace = 1) (tq : Q.trace = 1) :
    let A := total m (half P) (half Q)
    let B := bias m (half P) (half Q)
    ∃ c : ℂ, (A+B)*(A+B) = c • (A+B) ∧ (A-B)*(A-B) = c • (A-B) := by
  let Z := value (exponent m) (half P+half Q)
  have e : (Z*Z*P).trace = (Z*Z*Q).trace :=
    spectral_weights hp hq pa pb tp tq (fun x => x ^ exponent m)
  have a : ∀ X : Sq ι, (2:ℝ) • Renyi.sandwich m (half P+half Q) (half X) = Z*X*Z := by
    intro X
    change (2:ℝ) • (Z*((1/2:ℝ) • X)*Z) = Z*X*Z
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    norm_num
  dsimp only
  rw [(combined m (half P) (half Q)).1,(combined m (half P) (half Q)).2,a,a]
  exact ⟨_,pa.normalized Z,by rw [e]; exact pb.normalized Z⟩


end FormalResearch.Quantum.Renyi.Lower.Six
