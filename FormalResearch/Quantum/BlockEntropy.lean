import FormalResearch.Quantum.BinaryXor

/-!
# Operational bridge: conditional entropy as the entropy of a CQ block state

No probability or density-matrix conventions are implicit. Bit branches
are subnormalized, the joint state is a direct sum, and tracing out the
classical bit adds its two diagonal blocks. The trace entropy is
calculated by real continuous functional calculus on complex matrices.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {P Q : Sq ι} {R S : Sq κ}

def cq (P Q : Sq ι) : Sq (ι ⊕ ι) := Matrix.fromBlocks P 0 0 Q

def marginal (T : Sq (ι ⊕ ι)) : Sq ι :=
  T.submatrix Sum.inl Sum.inl + T.submatrix Sum.inr Sum.inr

def vonNeumann (T : Sq ι) : ℝ := -entropyTrace T

def conditionalEntropy (T : Sq (ι ⊕ ι)) : ℝ := vonNeumann T - vonNeumann (marginal T)

omit [Fintype ι] [DecidableEq ι] in
theorem cq_marginal (P Q : Sq ι) : marginal (cq P Q) = P+Q := rfl

omit [DecidableEq ι] in
theorem cq_pos (hp : P.PosSemidef) (hq : Q.PosSemidef) : (cq P Q).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.isHermitian.fromBlocks
    conjTranspose_zero hq.isHermitian,?_⟩
  intro x
  have e : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    funext j
    cases j <;> rfl
  rw [cq,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add,e,sumElim_dotProduct_sumElim]
  exact add_nonneg (hp.dotProduct_mulVec_nonneg _) (hq.dotProduct_mulVec_nonneg _)

omit [DecidableEq ι] in
theorem cq_trace (P Q : Sq ι) : (cq P Q).trace = (P+Q).trace := by
  rw [trace_add]
  unfold Matrix.trace
  rw [Fintype.sum_sum_type]
  rfl

theorem entropy_roots (hp : P.IsHermitian) :
    entropyTrace P = (P.charpoly.roots.map (fun z : ℂ => z.re * log z.re)).sum := by
  rw [entropyTrace,hp.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,
    trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul,trace_diagonal,
    hp.roots_charpoly_eq_eigenvalues,Multiset.map_map,Finset.sum_map_val,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((hp.eigenvalues i * log (hp.eigenvalues i):ℝ):ℂ)).re = _
  simp [Function.comp_def]

theorem entropy_blocks (hp : P.IsHermitian) (hq : Q.IsHermitian) :
    entropyTrace (cq P Q) = entropyTrace P + entropyTrace Q := by
  have h : (cq P Q).IsHermitian := hp.fromBlocks conjTranspose_zero hq
  rw [entropy_roots h,entropy_roots hp,entropy_roots hq,cq,charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero P.charpoly_monic.ne_zero Q.charpoly_monic.ne_zero),
    Multiset.map_add,Multiset.sum_add]

theorem conditional_eq (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    conditionalEntropy (cq P Q) = conditional P Q := by
  rw [conditionalEntropy,cq_marginal,vonNeumann,vonNeumann,
    entropy_blocks hp.isHermitian hq.isHermitian,conditional]
  ring

/-- Upper bound on the literal conditional von Neumann entropy of
the parity CQ state, with its positivity and trace-one checks. -/
theorem binary_xor_von_neumann
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tn : (R+S).trace = 1) :
    let T := cq (xorZero P Q R S) (xorOne P Q R S)
    T.PosSemidef ∧ T.trace = 1 ∧
    conditionalEntropy T ≤ log 2 -
      (log 2 - conditionalEntropy (cq P Q)) * (log 2 - conditionalEntropy (cq R S)) / log 2 := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  refine ⟨cq_pos z o,?_,?_⟩
  · rw [cq_trace,xor_marginal,trace_kronecker,tm,tn,one_mul]
  · rw [conditional_eq z o,conditional_eq hp hq,conditional_eq hr hs]
    exact binary_xor_entropy hp hq tm hr hs tn

end FormalResearch.Quantum.Erasure
