import FormalResearch.Quantum.ErasureSectors
import FormalResearch.Quantum.OrthogonalEntropy

/-!
# Every erasure experiment gives equality

The entropy of the parity state splits into two revealing sectors
(which retain the other experiment, up to a known sign) and one sector
which contributes zero information. All identities are homogeneous.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B C M D : Sq ι} {N E : Sq κ}

theorem OrthogonalStates.revealed_mass (s : OrthogonalStates A B C) :
    deficit (A+B+C) (A-B) = (A.trace.re + B.trace.re)*log 2 := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := s
  have a2 := a.smul (by norm_num : (0:ℝ) ≤ 2)
  have b2 := b.smul (by norm_num : (0:ℝ) ≤ 2)
  rw [deficit,show A+B+C+(A-B) = (2:ℝ) • A+C by rw [two_smul]; abel,
    show A+B+C-(A-B) = (2:ℝ) • B+C by rw [two_smul]; abel,
    entropy_perp a2.isHermitian c.isHermitian (by rw [Matrix.smul_mul,ac,smul_zero]),
    entropy_perp b2.isHermitian c.isHermitian (by rw [Matrix.smul_mul,bc,smul_zero]),
    entropy_sectors a.isHermitian b.isHermitian c.isHermitian ab ac bc,
    trace_double a,trace_double b]
  ring

theorem OrthogonalStates.tensor_entropy (s : OrthogonalStates A B C)
    {U V W : Sq κ} (u : U.PosSemidef) (v : V.PosSemidef) (w : W.PosSemidef) :
    entropyTrace (A ⊗ₖ U + B ⊗ₖ V + C ⊗ₖ W) =
      (A.trace.re*entropyTrace U + entropyTrace A*U.trace.re) +
      (B.trace.re*entropyTrace V + entropyTrace B*V.trace.re) +
      (C.trace.re*entropyTrace W + entropyTrace C*W.trace.re) := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := s
  rw [entropy_sectors (a.kronecker u).isHermitian (b.kronecker v).isHermitian
    (c.kronecker w).isHermitian (by rw [← mul_kronecker_mul,ab,zero_kronecker])
    (by rw [← mul_kronecker_mul,ac,zero_kronecker])
    (by rw [← mul_kronecker_mul,bc,zero_kronecker]),
    FormalResearch.Quantum.Erasure.tensor_entropy a u,
    FormalResearch.Quantum.Erasure.tensor_entropy b v,
    FormalResearch.Quantum.Erasure.tensor_entropy c w]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem sub_tensor (A B : Sq ι) (N : Sq κ) : (A-B) ⊗ₖ N = A ⊗ₖ N - B ⊗ₖ N := by
  ext i j
  simp only [Matrix.sub_apply,kroneckerMap_apply,sub_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem tensor_sub (A : Sq ι) (N E : Sq κ) : A ⊗ₖ (N-E) = A ⊗ₖ N - A ⊗ₖ E := by
  rw [sub_eq_add_neg,kronecker_add,kronecker_neg,sub_eq_add_neg]

theorem OrthogonalStates.parity_mass (s : OrthogonalStates A B C)
    (n : N.PosSemidef) (p : (N+E).PosSemidef) (q : (N-E).PosSemidef) :
    deficit ((A+B+C) ⊗ₖ N) ((A-B) ⊗ₖ E) =
      (A.trace.re + B.trace.re)*deficit N E := by
  have e : (A+B+C) ⊗ₖ N + (A-B) ⊗ₖ E = A ⊗ₖ (N+E) + B ⊗ₖ (N-E) + C ⊗ₖ N := by
    rw [add_kronecker,add_kronecker,sub_tensor,kronecker_add,tensor_sub]
    abel
  have f : (A+B+C) ⊗ₖ N - (A-B) ⊗ₖ E = A ⊗ₖ (N-E) + B ⊗ₖ (N+E) + C ⊗ₖ N := by
    rw [add_kronecker,add_kronecker,sub_tensor,kronecker_add,tensor_sub]
    abel
  rw [deficit,e,f,add_kronecker,add_kronecker,s.tensor_entropy p q n,s.tensor_entropy q p n,
    s.tensor_entropy n n n,trace_add,trace_sub,Complex.add_re,Complex.sub_re,deficit]
  ring

theorem ErasureSplit.equality (s : ErasureSplit M D)
    (n : N.PosSemidef) (p : (N+E).PosSemidef) (q : (N-E).PosSemidef) :
    deficit M D * deficit N E = log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  obtain ⟨A,B,C,h,rfl,rfl⟩ := s
  rw [h.revealed_mass,h.parity_mass n p q]
  ring

theorem entropy_reindex (e : ι ≃ κ) (hm : M.IsHermitian) (hn : N.IsHermitian)
    (h : Matrix.reindex e e M = N) : entropyTrace M = entropyTrace N := by
  rw [entropy_roots hm,entropy_roots hn,← h,charpoly_reindex]

theorem deficit_swap
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    deficit (M ⊗ₖ N) (D ⊗ₖ E) = deficit (N ⊗ₖ M) (E ⊗ₖ D) := by
  have a : entropyTrace (M ⊗ₖ N + D ⊗ₖ E) = entropyTrace (N ⊗ₖ M + E ⊗ₖ D) := by
    apply entropy_reindex (Equiv.prodComm ι κ) (joint_psd hp hn hb hc).isHermitian
      (joint_psd hb hc hp hn).isHermitian
    ext i j
    simp [joint,mul_comm]
  have b : entropyTrace (M ⊗ₖ N - D ⊗ₖ E) = entropyTrace (N ⊗ₖ M - E ⊗ₖ D) := by
    apply entropy_reindex (Equiv.prodComm ι κ) (joint_minus hp hn hb hc).isHermitian
      (joint_minus hb hc hp hn).isHermitian
    ext i j
    simp [mul_comm]
  rw [deficit,deficit,a,b,tensor_entropy hm ha,tensor_entropy ha hm]
  ring

theorem equality_of_erasure
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (s : ErasureSplit M D ∨ ErasureSplit N E) :
    deficit M D * deficit N E = log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  rcases s with s|s
  · exact s.equality ha hb hc
  rw [mul_comm (deficit M D),deficit_swap hm hp hn ha hb hc]
  exact s.equality hm hp hn

end FormalResearch.Quantum.Erasure
