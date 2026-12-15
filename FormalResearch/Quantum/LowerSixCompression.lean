import FormalResearch.Quantum.LowerSixReflected

/-!
# A common projection scale and the pure dual shape

Rank-one compressions evaluate their middle factor by a trace.
This forces the squared dual contrast to be proportional to the
squared dual total, without a nonsingularity assumption.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def DualShape (P Q : Sq ι) :=
  let A := total 6 P Q
  let B := bias 6 P Q
  Balanced (dualA A B (price P Q)) (dualB A B (price P Q)) (pick (32/price P Q))

variable {r p : ℝ}

omit [DecidableEq ι] in
theorem PureState.pressed (h : PureState P) (Z Y : Sq ι) :
    (Z*P*Z)*Y*(Z*P*Z) = (Z*P*Z*Y).trace • (Z*P*Z) := by
  calc
    _ = Z*(P*(Z*Y*Z)*P)*Z := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h.within,Matrix.mul_smul,Matrix.smul_mul]
      have k : (P*(Z*Y*Z)).trace = (Z*P*Z*Y).trace := by
        rw [← Matrix.mul_assoc,trace_mul_cycle]
        simp only [Matrix.mul_assoc]
      rw [k]

omit [DecidableEq ι] in
theorem compressed_square {U V X Y : Sq ι} {c : ℂ}
    (hu : U.IsHermitian) (hx : X.IsHermitian) (a : U*U = X) (b : V*V = Y)
    (s : X*X = c • X) (k : X*Y*X = (X*Y).trace • X) (hc : c ≠ 0) :
    U*V*(V*U) = ((X*Y).trace/c^2) • (X*X) := by
  obtain ⟨i,j⟩ := sqrt_scale hx hu a s
  apply (smul_right_injective (Sq ι) (pow_ne_zero 2 hc))
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ (pow_ne_zero 2 hc)]
  calc
    _ = (U*X)*Y*(X*U) := by
      rw [i,j,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq,
        ← b,← Matrix.mul_assoc U V V,Matrix.mul_assoc (U*V)]
    _ = U*(X*Y*X)*U := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [k,Matrix.mul_smul,Matrix.smul_mul,← a]
      simp only [Matrix.mul_assoc]

theorem scalar_nn {X Y : Sq ι} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X*Y).trace := by
  let U := CFC.sqrt X
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have f : U*U = X := CFC.sqrt_mul_sqrt_self _ hx.nonneg
  have n := (hy.conjTranspose_mul_mul_same U).trace_nonneg
  rw [a.isHermitian.eq,trace_mul_cycle,f] at n
  exact n

theorem to_real {c : ℂ} (e : 0 ≤ c) : (c.re:ℂ) = c := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp e).2

theorem block_shape {X Y : Sq ι} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (e : X.trace = Y.trace) (c : X.trace ≠ 0)
    (p : X*X = X.trace • X) (q : Y*Y = Y.trace • Y)
    (k : X*Y*X = (X*Y).trace • X) (l : Y*X*Y = (Y*X).trace • Y) :
    ∃ r : ℝ, 0 ≤ r ∧ (off (CFC.sqrt X) (CFC.sqrt Y))^2 = r • (cq X Y)^2 := by
  let U := CFC.sqrt X
  let V := CFC.sqrt Y
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have i : U*U = X := CFC.sqrt_mul_sqrt_self _ hx.nonneg
  have j : V*V = Y := CFC.sqrt_mul_sqrt_self _ hy.nonneg
  have u := compressed_square a.isHermitian hx.isHermitian i j p k c
  have v := compressed_square b.isHermitian hy.isHermitian j i q l (e ▸ c)
  rw [trace_mul_comm Y X,← e] at v
  let r := (X*Y).trace.re / (X.trace.re)^2
  have nn := (Complex.nonneg_iff.mp (scalar_nn hx hy)).1
  refine ⟨r,div_nonneg nn (sq_nonneg _),?_⟩
  have g : (r:ℂ) = (X*Y).trace / X.trace^2 := by
    unfold r
    rw [Complex.ofReal_div,Complex.ofReal_pow,
      to_real (scalar_nn hx hy),to_real hx.trace_nonneg]
  have z (D : Sq ι) : r • D = ((X*Y).trace / X.trace^2) • D := by
    ext x y
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,g,smul_eq_mul]
  change (off U V)^2 = r • (cq X Y)^2
  simp [sq,off,cq,fromBlocks_multiply,fromBlocks_smul,u,v,z]


end FormalResearch.Quantum.Renyi.Lower.Six
