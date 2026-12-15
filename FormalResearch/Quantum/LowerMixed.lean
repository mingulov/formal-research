import FormalResearch.Quantum.LowerCS

/-!
# A mixed quartic trace estimate

Write C = |B|. The chain uses Tr A³C and Tr AC³, then pairs
AB+BA with BC. In particular, it does not replace ABAB by AABB.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

variable {C : Sq ι}

theorem absolute_factor (hb : B.IsHermitian) :
    ∃ C : Sq ι, C.PosSemidef ∧ C*C = B*B ∧ Commute C B := by
  have p := posSemidef_conjTranspose_mul_self B
  rw [hb.eq] at p
  refine ⟨CFC.sqrt (B*B),Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    CFC.sqrt_mul_sqrt_self _ p.nonneg,?_⟩
  rw [CFC.sqrt_eq_cfc]
  exact ((Commute.refl B).mul_left (Commute.refl B)).cfc_nnreal _

theorem outer_cs (ha : A.IsHermitian) (hc : C.IsHermitian) (e : C*C = B*B) :
    (A*A*A*C).trace.re^2 ≤ w A * u A B := by
  have t := cs (A*A) (A*C)
  simp only [conjTranspose_mul,ha.eq,hc.eq,← Matrix.mul_assoc] at t
  have q : (C*A*A*C).trace = (A*A*B*B).trace := by
    rw [Matrix.mul_assoc C A A,Matrix.mul_assoc C,trace_mul_comm C,
      Matrix.mul_assoc,e,← Matrix.mul_assoc]
  rw [q] at t
  exact t

theorem mixed_cs (ha : A.PosSemidef) (hc : C.PosSemidef) (e : C*C = B*B) :
    (u A B)^2 ≤ (A*A*A*C).trace.re * (A*C*C*C).trace.re := by
  have t := weighted_cs ha hc A C
  rw [ha.isHermitian.eq,hc.isHermitian.eq] at t
  have q : (C*A*C*C).trace = (A*C*C*C).trace := by
    rw [Matrix.mul_assoc C A C,Matrix.mul_assoc C,trace_mul_comm C]
  rw [q,Matrix.mul_assoc (A*A) C C,e,← Matrix.mul_assoc] at t
  exact t

theorem anticomm_cs (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (e : C*C = B*B) (c : Commute C B) :
    2*(A*C*C*C).trace.re^2 ≤ (u A B+v A B)*w B := by
  have t := cs (A*B+B*A) (B*C)
  have f : (A*B+B*A)ᴴ = A*B+B*A := by
    rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,add_comm]
  have k : (B*C)ᴴ = B*C := by rw [conjTranspose_mul,hc.eq,hb.eq,c.eq]
  have r : B*C*(B*C) = B*B*B*B := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc B C B,c.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc (B*B),e,← Matrix.mul_assoc]
  have y : ((A*B+B*A)*(B*C)).trace = (A*C*C*C).trace + (A*C*C*C).trace := by
    rw [Matrix.add_mul,trace_add,Matrix.mul_assoc B A (B*C),trace_mul_comm B,
      Matrix.mul_assoc A (B*C),Matrix.mul_assoc B C B,c.eq,← Matrix.mul_assoc B B C]
    simp only [Matrix.mul_assoc A C C,e,Matrix.mul_assoc]
  obtain ⟨a,_,d,l⟩ := rotations A B
  rw [f,k,r,y,Complex.add_re,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add] at t
  simp only [← Matrix.mul_assoc,trace_add,Complex.add_re,a,d,l] at t
  unfold u v w
  linarith

theorem sharpen {U V W H s t : ℝ} (vp : 0 ≤ V) (vu : V ≤ U) (hp : 0 ≤ H) (wp : 0 ≤ W)
    (a : s^2 ≤ H*U) (b : U^2 ≤ s*t) (c : 2*t^2 ≤ (U+V)*W) :
    2*U^2 + U*(U-V) ≤ 2*H*W := by
  have up := vp.trans vu
  rcases up.eq_or_lt with z|p
  · rw [← z]
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp) wp
  have t1 := pow_le_pow_left₀ (sq_nonneg U) b 2
  rw [mul_pow] at t1
  have t2 := mul_le_mul a c (by positivity) (by positivity)
  have t3 : 2*U^3 ≤ H*(U+V)*W := by
    apply le_of_mul_le_mul_left _ p
    linarith
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg p vp)
  linarith [mul_nonneg up (sq_nonneg (U-V))]

theorem strengthened_moment (ha : A.PosSemidef) (hb : B.IsHermitian) :
    2*(u A B)^2 + u A B*(u A B-v A B) ≤ 2*w A*w B := by
  obtain ⟨C,hc,e,c⟩ := absolute_factor hb
  have pv : 0 ≤ v A B := by
    have r := cross_nonnegative ha ha B
    rw [crossGram,hb.eq,(rotations A B).2.2.2] at r
    exact r
  exact sharpen pv (first_gap ha.isHermitian hb).1 (last_nonneg ha.isHermitian)
    (last_nonneg hb) (outer_cs ha.isHermitian hc.isHermitian e) (mixed_cs ha hc e)
    (anticomm_cs ha.isHermitian hb hc.isHermitian e c)

end FormalResearch.Quantum.Renyi.Lower
