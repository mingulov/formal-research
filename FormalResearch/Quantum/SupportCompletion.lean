import FormalResearch.Quantum.ErasureSufficiency

/-!
# Filling the null space by a disjoint erasure sector

A full-rank completion is exact, unlike smoothing by white noise.
The extra mass lives entirely in the original kernel and has zero
contrast. It changes neither the deficit nor its parity counterpart.
The observable for the completed state restricts to the original one.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D K : Sq ι} {N E L : Sq κ}

theorem kernel_fill (hm : M.PosSemidef) :
    ∃ K : Sq ι, K.PosSemidef ∧ M*K = 0 ∧ (M+K).PosDef := by
  let U : Sq ι := hm.isHermitian.eigenvectorUnitary
  let a := hm.isHermitian.eigenvalues
  let d : ι → ℂ := fun i => (a i : ℂ)
  let k : ι → ℂ := fun i => if a i = 0 then 1 else 0
  have uu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hm.isHermitian.eigenvectorUnitary
  have uunit : IsUnit U := Unitary.isUnit_coe
  have spec : M = U * diagonal d * Uᴴ := hm.isHermitian.spectral_theorem
  have psd : (diagonal k).PosSemidef := by
    refine posSemidef_diagonal_iff.mpr (fun i => ?_)
    unfold k
    split <;> simp
  have pd : (diagonal d + diagonal k).PosDef := by
    rw [diagonal_add,posDef_diagonal_iff]
    intro i
    have e : 0 ≤ a i := hm.eigenvalues_nonneg i
    unfold k d
    rcases e.eq_or_lt with h|h
    · simp [← h]
    · rw [if_neg h.ne',add_zero,Complex.pos_iff]
      exact ⟨h,rfl⟩
  have zero : diagonal d * diagonal k = 0 := by
    rw [diagonal_mul_diagonal]
    have eq : (fun i => d i * k i) = fun _ => 0 := by
      funext i
      unfold d k
      split <;> simp_all only [Complex.ofReal_zero,zero_mul,mul_zero]
    rw [eq,diagonal_zero]
  refine ⟨U * diagonal k * Uᴴ,psd.mul_mul_conjTranspose_same _,?_,?_⟩
  · rw [spec,Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,uu,Matrix.one_mul,
      Matrix.mul_assoc U (diagonal d),← Matrix.mul_assoc (diagonal d),zero,Matrix.zero_mul,Matrix.mul_zero]
  · rw [spec,← Matrix.add_mul,← Matrix.mul_add]
    exact pd.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit uunit)

omit [DecidableEq ι] in
theorem contrast_kernel (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (mk : M*K = 0) : D*K = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let x := K *ᵥ v
  have mx : M *ᵥ x = 0 := by rw [show x = K *ᵥ v from rfl,mulVec_mulVec,mk,zero_mulVec]
  have e : (M+D) *ᵥ x = 0 := by
    apply kernel_of_zero_energy hp
    have a := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg x)).1
    have b := (Complex.nonneg_iff.mp (hn.dotProduct_mulVec_nonneg x)).1
    rw [add_mulVec,mx,zero_add] at a ⊢
    rw [sub_mulVec,mx,zero_sub,dotProduct_neg,Complex.neg_re] at b
    linarith
  rw [add_mulVec,mx,zero_add] at e
  rw [zero_mulVec,← mulVec_mulVec]
  exact e

omit [DecidableEq ι] in
theorem perp_reverse (hm : M.IsHermitian) (hk : K.IsHermitian) (e : M*K = 0) :
    K*M = 0 := by
  have h := congrArg Matrix.conjTranspose e
  rwa [conjTranspose_mul,hm.eq,hk.eq,conjTranspose_zero] at h

theorem QuantumErasure.restrict (s : QuantumErasure (M+K) D)
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (hk : K.PosSemidef) (mk : M*K = 0) (pd : (M+K).PosDef) :
    QuantumErasure M D := by
  obtain ⟨T,ht,t3,td⟩ := s
  have km := perp_reverse hm.isHermitian hk.isHermitian mk
  have kd := perp_reverse (contrast_hermitian hm.isHermitian hp.isHermitian)
    hk.isHermitian (contrast_kernel hp hn mk)
  have kt : K*T = 0 := by
    have e : (M+K)*K = K*(M+K) := by rw [Matrix.add_mul,Matrix.mul_add,mk,km]
    have v : (M+K)*(K*T) = 0 := by rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,td,kd]
    have g := congrArg (fun A => (M+K)⁻¹*A) v
    simpa only [← Matrix.mul_assoc,left_inverse pd,Matrix.one_mul,Matrix.mul_zero] using g
  rw [Matrix.add_mul,kt,add_zero] at td
  exact ⟨T,ht,t3,td⟩

theorem deficit_fill (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (hk : K.PosSemidef) (mk : M*K = 0) : deficit (M+K) D = deficit M D := by
  have dk := contrast_kernel hp hn mk
  rw [deficit,show M+K+D = M+D+K by abel,show M+K-D = M-D+K by abel,
    entropy_perp hp.isHermitian hk.isHermitian (by rw [Matrix.add_mul,mk,dk,zero_add]),
    entropy_perp hn.isHermitian hk.isHermitian (by rw [Matrix.sub_mul,mk,dk,sub_zero]),
    entropy_perp hm.isHermitian hk.isHermitian mk,deficit]
  ring

theorem pair_fill (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (hk : K.PosSemidef) (mk : M*K = 0)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (hl : L.PosSemidef) (nl : N*L = 0) :
    deficit ((M+K) ⊗ₖ (N+L)) (D ⊗ₖ E) = deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  have b : (N+L+E).PosSemidef := by
    rw [show N+L+E = N+E+L by abel]
    exact hb.add hl
  have c : (N+L-E).PosSemidef := by
    rw [show N+L-E = N-E+L by abel]
    exact hc.add hl
  have a := ha.add hl
  have f : (M ⊗ₖ (N+L)) * (K ⊗ₖ (N+L)) = 0 := by
    rw [← mul_kronecker_mul,mk,zero_kronecker]
  have g : (M ⊗ₖ N) * (M ⊗ₖ L) = 0 := by
    rw [← mul_kronecker_mul,nl,kronecker_zero]
  rw [add_kronecker,deficit_fill (hm.kronecker a) (joint_psd hp hn b c)
    (joint_minus hp hn b c) (hk.kronecker a) f,kronecker_add,
    deficit_fill (hm.kronecker ha) (joint_psd hp hn hb hc)
      (joint_minus hp hn hb hc) (hm.kronecker hl) g]

end FormalResearch.Quantum.Erasure
