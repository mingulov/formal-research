import FormalResearch.Quantum.PetzLiftSwap

/-!
# Alignment of overlapping eigenspaces

The cubic P²Q=PQ² permits noncommuting branches. Distinct positive
eigenvalues have orthogonal eigenspaces across the two branches.
The condition survives any common positive integer power or root.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def Aligned (P Q : Sq ι) := P*(P*Q) = (P*Q)*Q

omit [DecidableEq ι] in
theorem Aligned.symm (h : Aligned P Q) (p : P.IsHermitian) (q : Q.IsHermitian) : Aligned Q P := by
  simpa only [Aligned,conjTranspose_mul,p.eq,q.eq] using congrArg (fun Z => Zᴴ) (show P*(P*Q) = (P*Q)*Q from h).symm

omit [DecidableEq ι] in
theorem Aligned.scale (h : Aligned P Q) (c : ℝ) : Aligned (c • P) (c • Q) := by
  unfold Aligned at h ⊢
  simp only [Matrix.smul_mul,Matrix.mul_smul,h]

omit [DecidableEq ι] in
theorem aligned_scale_iff (c : ℝ) (hc : 0 < c) : Aligned (c • P) (c • Q) ↔ Aligned P Q := by
  refine ⟨fun h => ?_,fun h => h.scale c⟩
  simpa only [inv_smul_smul₀ hc.ne'] using h.scale c⁻¹

theorem Aligned.power (h : Aligned P Q) (hm : 0 < m) : Aligned (P^m) (Q^m) := by
  have g : SemiconjBy (P*Q) Q P := (show P*(P*Q) = (P*Q)*Q from h).symm
  have t := (g.pow_right m).eq
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have e : P^(n+1)*Q^(n+1) = P^n*(P*Q)*Q^n := by
    rw [pow_succ,pow_succ' Q,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have x := (Commute.pow_pow_self P (n+1) n).eq
  have y := (Commute.pow_pow_self Q (n+1) n).eq
  rw [Aligned,e,← Matrix.mul_assoc,← Matrix.mul_assoc,x,Matrix.mul_assoc _ _ (P*Q),
    ← t,Matrix.mul_assoc,Matrix.mul_assoc (P^n*(P*Q)),← y]
  simp only [Matrix.mul_assoc]

theorem Aligned.roots (h : Aligned P Q) (p : P.PosSemidef) (q : Q.PosSemidef)
    (hm : 0 < m) : Aligned (root m P) (root m Q) := by
  let c := 1/(m:ℝ)-1
  let U := value c P
  let V := value c Q
  have t : P*Q*root m Q = root m P*(P*Q) :=
    functional_swap q.isHermitian p.isHermitian
      (show P*(P*Q) = (P*Q)*Q from h).symm (fun x => x^(1/(m:ℝ)))
  have e : root m P * root m Q = U*(P*Q)*V := by
    rw [root_support p hm,root_support q hm,(value_self _ Q).eq]
    simp only [U,V,c,Matrix.mul_assoc]
  have x : Commute (root m P) U := (value_self c P).symm.cfc_real _
  have y : Commute (root m Q) V := (value_self c Q).symm.cfc_real _
  rw [Aligned,e,← Matrix.mul_assoc,← Matrix.mul_assoc,x.eq,Matrix.mul_assoc _ _ (P*Q),
    ← t,Matrix.mul_assoc,Matrix.mul_assoc (U*(P*Q)),← y.eq]
  simp only [Matrix.mul_assoc]

theorem aligned_roots_iff (p : P.PosSemidef) (q : Q.PosSemidef) (hm : 0 < m) :
    Aligned (root m P) (root m Q) ↔ Aligned P Q := by
  refine ⟨fun h => ?_,fun h => h.roots p q hm⟩
  simpa only [root_power p hm,root_power q hm] using h.power hm

end FormalResearch.Quantum.Renyi.Petz
