import FormalResearch.Quantum.BlockEntropy

/-!
# Entropy on independent and orthogonally supported components

These identities are valid for unnormalized states, including zero.
In particular there is no entropy-of-a-normalized-state convention
hidden in the product formula or support extension.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B C : Sq ι} {N E : Sq κ}

theorem charpoly_perp (h : A*B = 0) :
    A.charpoly * B.charpoly = (A+B).charpoly * (0 : Sq ι).charpoly := by
  unfold Matrix.charpoly Matrix.charmatrix
  rw [← det_mul,← det_mul,map_add,map_zero,sub_zero,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,← map_mul Polynomial.C.mapMatrix A B,h,map_zero,sub_zero,
    Matrix.sub_mul,Matrix.add_mul,scalar_comm Polynomial.X (fun _ => Commute.all _ _)
      (Polynomial.C.mapMatrix B)]
  congr 1
  abel

theorem entropy_zero : entropyTrace (0:Sq ι) = 0 := by
  simp [entropyTrace,cfc_apply_zero]

theorem entropy_perp (ha : A.IsHermitian) (hb : B.IsHermitian) (h : A*B = 0) :
    entropyTrace (A+B) = entropyTrace A + entropyTrace B := by
  have e := congrArg (fun p : Polynomial ℂ =>
      (p.roots.map (fun z : ℂ => z.re * log z.re)).sum) (charpoly_perp h)
  simp only [Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero),
    Polynomial.roots_mul (mul_ne_zero (A+B).charpoly_monic.ne_zero
      (0:Sq ι).charpoly_monic.ne_zero),Multiset.map_add,Multiset.sum_add] at e
  have h0 : (0:Sq ι).IsHermitian := conjTranspose_zero
  rw [← entropy_roots ha,← entropy_roots hb,← entropy_roots (ha.add hb),
    ← entropy_roots h0,entropy_zero,add_zero] at e
  exact e.symm

theorem entropy_sectors (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian)
    (ab : A*B = 0) (ac : A*C = 0) (bc : B*C = 0) :
    entropyTrace (A+B+C) = entropyTrace A + entropyTrace B + entropyTrace C := by
  rw [entropy_perp (ha.add hb) hc (by rw [Matrix.add_mul,ac,bc,zero_add]),
    entropy_perp ha hb ab]

theorem entropy_spec (ha : A.IsHermitian) :
    entropyTrace A = ∑ i, ha.eigenvalues i * log (ha.eigenvalues i) := by
  rw [entropy_roots ha,ha.roots_charpoly_eq_eigenvalues,Multiset.map_map,Finset.sum_map_val]
  rfl

theorem trace_spec (ha : A.IsHermitian) :
    A.trace.re = ∑ i, ha.eigenvalues i := by
  rw [ha.trace_eq_sum_eigenvalues,Complex.re_sum]
  rfl

theorem roots_diagonal (a : ι → ℂ) :
    (Matrix.diagonal a).charpoly.roots = Finset.univ.val.map a := by
  rw [charpoly_diagonal,Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])]
  simp

private theorem spectral_coords (ha : A.IsHermitian) :
    ∃ U V : Sq ι, V*U = 1 ∧
      A = U * Matrix.diagonal (fun i => (ha.eigenvalues i : ℂ)) * V := by
  refine ⟨ha.eigenvectorUnitary,↑(star ha.eigenvectorUnitary),
    Unitary.coe_star_mul_self _,?_⟩
  exact ha.spectral_theorem

theorem tensor_roots (ha : A.IsHermitian) (hb : N.IsHermitian) :
    (A ⊗ₖ N).charpoly.roots = Finset.univ.val.map
      (fun i : ι × κ => (ha.eigenvalues i.1 : ℂ) * (hb.eigenvalues i.2 : ℂ)) := by
  obtain ⟨U,V,vu,e⟩ := spectral_coords ha
  obtain ⟨W,Z,zw,g⟩ := spectral_coords hb
  conv_lhs => rw [e,g,mul_kronecker_mul,mul_kronecker_mul,charpoly_mul_comm,
    ← Matrix.mul_assoc,← mul_kronecker_mul,vu,zw,one_kronecker_one,Matrix.one_mul,
    diagonal_kronecker_diagonal,roots_diagonal]

private theorem tensor_scalar (a b : ℝ) :
    a*b*log (a*b) = a*(b*log b) + (a*log a)*b := by
  by_cases h : a = 0
  · simp [h]
  by_cases k : b = 0
  · simp [k]
  rw [Real.log_mul h k]
  ring

theorem tensor_entropy (ha : A.PosSemidef) (hb : N.PosSemidef) :
    entropyTrace (A ⊗ₖ N) = A.trace.re * entropyTrace N + entropyTrace A * N.trace.re := by
  rw [entropy_roots (ha.kronecker hb).isHermitian,
    tensor_roots ha.isHermitian hb.isHermitian,Multiset.map_map,Finset.sum_map_val,
    trace_spec ha.isHermitian,trace_spec hb.isHermitian,
    entropy_spec ha.isHermitian,entropy_spec hb.isHermitian,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_def,← Complex.ofReal_mul,Complex.ofReal_re]
  exact tensor_scalar _ _

end FormalResearch.Quantum.Erasure
