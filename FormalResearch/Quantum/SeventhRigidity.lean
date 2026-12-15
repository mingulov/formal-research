import FormalResearch.Quantum.SeventhCone

/-!
# Two zero gaps force an erasure at order seven

No cancellation of a singular weight is needed: a weighted
commutator gives an unweighted one after a Gram reduction, and
an extra right factor of B is removed by a second Gram reduction.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def spanSeven (A B : Sq ι) := r₁ A B + r₇ A B

theorem r_one_commute (ha : A.PosSemidef) (hb : B.IsHermitian) (h : r₁ A B = 0) :
    Commute A B := by
  let X := A*B-B*A
  have t := (weighted_gram ha _).2 ((r_one ha.isHermitian hb).trans h)
  have f : A*(A*X) = 0 := by
    simpa only [X,Matrix.mul_sub,← Matrix.mul_assoc] using t
  have r : A*X = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,ha.isHermitian.eq,Matrix.mul_assoc,f,Matrix.mul_zero,trace_zero]
  have e := xy_gap ha.isHermitian hb
  change (Xᴴ*A*X).trace.re = _ at e
  rw [Matrix.mul_assoc,r,Matrix.mul_zero,trace_zero,Complex.zero_re] at e
  exact (xy_order ha hb).2 (sub_eq_zero.mp e.symm)

theorem r_seven_cubic (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (c : Commute A B) (h : r₇ A B = 0) : Cubic A B := by
  obtain ⟨p,p'⟩ := weighted_gram hp (B*A*B-B*B*B)
  obtain ⟨q,q'⟩ := weighted_gram hn (B*A*B+B*B*B)
  have e := r_seven ha.isHermitian hb
  have u := p' (by linarith)
  have v := q' (by linarith)
  have b4 : A*(B*A*B) = B*(B*B*B) := by
    have d : (2:ℝ) • (A*(B*A*B) - B*(B*B*B)) = 0 := by
      rw [two_smul]
      refine Eq.trans ?_ ((congrArg₂ (·+·) u v).trans (zero_add _))
      simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left (by norm_num))
  let Z := A^2*B-B^3
  have zb : Z*B = 0 := by
    rw [c.symm.eq] at b4
    simp only [← Matrix.mul_assoc] at b4
    simp only [Z,Matrix.sub_mul,pow_succ,pow_zero,Matrix.one_mul,b4,sub_self]
  have zz : Z*Zᴴ = 0 := by
    have adj : Zᴴ = B*(A*A)-B*(B*B) := by
      simp only [Z,pow_succ,pow_zero,Matrix.one_mul,conjTranspose_sub,conjTranspose_mul,
        ha.isHermitian.eq,hb.eq]
    rw [adj,Matrix.mul_sub,← Matrix.mul_assoc Z B (A*A),← Matrix.mul_assoc Z B (B*B),zb,
      Matrix.zero_mul,Matrix.zero_mul,sub_self]
  have z : Z = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [zz,trace_zero])
  exact ⟨c,(sub_eq_zero.mp z).symm⟩

theorem span_seven_cubic (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (h : spanSeven A B = 0) : Cubic A B := by
  have s := cone_seven ha hb hp hn
  unfold spanSeven at h
  exact r_seven_cubic ha hb hp hn (r_one_commute ha hb (by linarith [s.a,s.g]))
    (by linarith [s.a,s.g])

theorem cubic_coord (ha : A.IsHermitian) (hb : B.IsHermitian) (h : Cubic A B) :
    sA A B = sB A B ∧ sA A B = sC A B ∧ sA A B = sD A B ∧
    sA A B = sE A B ∧ sA A B = sF A B ∧ sA A B = sG A B ∧
    sA A B = sH A B ∧ sI A B = 0 := by
  have swap (U : Sq ι) : B*(A*U) = A*(B*U) := by
    rw [← Matrix.mul_assoc,h.1.symm.eq,Matrix.mul_assoc]
  have cubic : B*(B*B) = A*(A*B) := by
    simpa only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc] using h.2
  have t := (seven_real ha hb).1
  have imag := congrArg Complex.im t
  simp only [Complex.ofReal_im,Matrix.mul_assoc] at imag
  simp only [sA,sB,sC,sD,sE,sF,sG,sH,sI,Matrix.mul_assoc,
    h.1.symm.eq,swap,cubic,imag,and_self]

end FormalResearch.Quantum.Renyi
