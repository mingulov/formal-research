import FormalResearch.Quantum.ErasureEquality

/-!
# Support powers for the sandwiched down-arrow entropy

All exponents use spectral functional calculus. Negative powers
vanish at the zero eigenvalue. In particular tensor factorization and
the normalization identity do not require invertibility.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def value (t : ℝ) (A : Sq ι) := cfc (fun x : ℝ => x ^ t) A

def exponent (m : ℕ) : ℝ := (1-(m:ℝ))/(2*(m:ℝ))

def sandwich (m : ℕ) (A P : Sq ι) :=
  value (exponent m) A * P * value (exponent m) A

theorem spectral_action (h : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * (h.eigenvectorUnitary : Sq ι) =
      (h.eigenvectorUnitary : Sq ι) * diagonal (fun i => (f (h.eigenvalues i) : ℂ)) := by
  rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.mul_assoc,
    Unitary.coe_star_mul_self,Matrix.mul_one]
  rfl

theorem eigen_action (h : A.IsHermitian) :
    A * (h.eigenvectorUnitary : Sq ι) =
      (h.eigenvectorUnitary : Sq ι) * diagonal (fun i => (h.eigenvalues i : ℂ)) := by
  simpa only [cfc_id ℝ A h.isSelfAdjoint,id] using spectral_action h id

theorem intertwine (h : A.IsHermitian) (U : Sq ι) (d : ι → ℝ)
    (hu : A*U = U*diagonal (fun i => (d i:ℂ))) (f : ℝ → ℝ) :
    cfc f A * U = U * diagonal (fun i => (f (d i) : ℂ)) := by
  let W : Sq ι := h.eigenvectorUnitary
  let V := Wᴴ
  have wv : W*V = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have vw : V*W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have left : V*A = diagonal (fun i => (h.eigenvalues i:ℂ))*V := by
    have e : A*W = W*diagonal (fun i => (h.eigenvalues i:ℂ)) := eigen_action h
    calc
      _ = V*(A*W)*V := by rw [Matrix.mul_assoc,Matrix.mul_assoc,wv]; simp
      _ = _ := by rw [e,← Matrix.mul_assoc,vw,Matrix.one_mul]
  have comm : diagonal (fun i => (h.eigenvalues i:ℂ))*(V*U) =
      (V*U)*diagonal (fun i => (d i:ℂ)) := by
    rw [← Matrix.mul_assoc,← left,Matrix.mul_assoc,hu,Matrix.mul_assoc]
  have act : diagonal (fun i => (f (h.eigenvalues i):ℂ))*(V*U) =
      (V*U)*diagonal (fun i => (f (d i):ℂ)) := by
    ext i j
    have e := congrArg (fun M => M i j) comm
    simp only [diagonal_mul,mul_diagonal] at e ⊢
    by_cases hz : (V*U) i j = 0
    · simp [hz]
    rw [mul_comm ((V*U) i j)] at e
    rw [Complex.ofReal_injective (mul_right_cancel₀ hz e),mul_comm]
  have a : cfc f A * W = W * diagonal (fun i => (f (h.eigenvalues i):ℂ)) :=
    spectral_action h f
  calc
    _ = cfc f A * W * (V*U) := by rw [Matrix.mul_assoc,← Matrix.mul_assoc W,wv,Matrix.one_mul]
    _ = _ := by
      rw [a,Matrix.mul_assoc,act,← Matrix.mul_assoc,← Matrix.mul_assoc W,wv,Matrix.one_mul]

theorem value_tensor (h : A.PosSemidef) (k : N.PosSemidef) (t : ℝ) :
    value t (A ⊗ₖ N) = value t A ⊗ₖ value t N := by
  let U : Sq ι := h.isHermitian.eigenvectorUnitary
  let V : Sq κ := k.isHermitian.eigenvectorUnitary
  let a := h.isHermitian.eigenvalues
  let b := k.isHermitian.eigenvalues
  let d (i : ι × κ) := a i.1 * b i.2
  have e : (A ⊗ₖ N)*(U ⊗ₖ V) = (U ⊗ₖ V)*diagonal (fun i => (d i:ℂ)) := by
    rw [← mul_kronecker_mul]
    dsimp only [U,V]
    rw [eigen_action h.isHermitian,eigen_action k.isHermitian,
      mul_kronecker_mul,diagonal_kronecker_diagonal]
    simp only [d,a,b,Complex.ofReal_mul]
  have cmp : value t (A ⊗ₖ N)*(U ⊗ₖ V) =
      (value t A ⊗ₖ value t N)*(U ⊗ₖ V) := by
    unfold value
    rw [intertwine (h.kronecker k).isHermitian _ d e,← mul_kronecker_mul]
    dsimp only [U,V]
    rw [spectral_action h.isHermitian,spectral_action k.isHermitian,
      mul_kronecker_mul,diagonal_kronecker_diagonal]
    have eq (i : ι × κ) : ((d i ^ t : ℝ):ℂ) =
        ((a i.1 ^ t : ℝ):ℂ) * ((b i.2 ^ t : ℝ):ℂ) := by
      unfold d
      rw [Real.mul_rpow (h.eigenvalues_nonneg _) (k.eigenvalues_nonneg _),Complex.ofReal_mul]
    simp only [eq]
    rfl
  have uv : U*Uᴴ = 1 := Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  have vv : V*Vᴴ = 1 := Unitary.coe_mul_star_self k.isHermitian.eigenvectorUnitary
  have out := congrArg (fun M => M*(Uᴴ ⊗ₖ Vᴴ)) cmp
  simpa only [Matrix.mul_assoc,← mul_kronecker_mul,uv,vv,one_kronecker_one,Matrix.mul_one] using out

theorem sandwich_psd (m : ℕ) (A : Sq ι) (hp : P.PosSemidef) :
    (sandwich m A P).PosSemidef := by
  have h : (value (exponent m) A).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have e := hp.conjTranspose_mul_mul_same (value (exponent m) A)
  rwa [h.eq] at e

theorem sandwich_scale (h : A.PosSemidef) {m : ℕ} (hm : 0 < m) :
    (sandwich m A A)^m = A := by
  let t := exponent m
  let f (x : ℝ) := x^t
  have finite : (spectrum ℝ A).Finite := by
    rw [h.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have g : sandwich m A A = cfc (fun x : ℝ => f x * x * f x) A := by
    rw [cfc_mul (fun x => f x * x) f A (finite.continuousOn _) (finite.continuousOn _),
      cfc_mul f (fun x => x) A (finite.continuousOn _) (finite.continuousOn _),cfc_id' ℝ A h.isHermitian.isSelfAdjoint]
    rfl
  rw [g,← cfc_pow _ m _ (finite.continuousOn _) h.isHermitian.isSelfAdjoint]
  refine Eq.trans (cfc_congr ?_) (cfc_id ℝ A h.isHermitian.isSelfAdjoint)
  intro x hx
  have nn : 0 ≤ x := spectrum_nonneg_of_nonneg h.nonneg hx
  rcases nn.eq_or_lt with z|p
  · simp [← z,zero_pow hm.ne']
  change (x^t*x*x^t)^m = x
  have ex : (t+1+t)*(m:ℝ) = 1 := by
    unfold t exponent
    field_simp
    ring
  rw [show x^t*x = x^(t+1) by rw [Real.rpow_add p,Real.rpow_one],
    ← Real.rpow_add p,← Real.rpow_mul_natCast p.le,ex,Real.rpow_one]

end FormalResearch.Quantum.Renyi
