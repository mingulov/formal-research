import FormalResearch.Quantum.RenyiCQ

/-!
# The three ordered moments at Rényi order four

Cyclic trace reduction, not a commutative binomial formula, leaves
two different mixed words. Their difference is the squared commutator
norm divided by two. The second difference is another Gram trace.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def u (A B : Sq ι) := (A*A*B*B).trace.re
def v (A B : Sq ι) := (A*B*A*B).trace.re
def w (B : Sq ι) := (B*B*B*B).trace.re

def moment (A B : Sq ι) := 4*u A B + 2*v A B + w B

omit [DecidableEq ι] in
theorem cyclic (A B C D : Sq ι) :
    (A*B*C*D).trace = (D*A*B*C).trace := by
  rw [trace_mul_cycle,← Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem rotations (A B : Sq ι) :
    (B*A*A*B).trace = (A*A*B*B).trace ∧
    (B*B*A*A).trace = (A*A*B*B).trace ∧
    (A*B*B*A).trace = (A*A*B*B).trace ∧
    (B*A*B*A).trace = (A*B*A*B).trace := by
  have a := (cyclic A A B B).symm
  have b := (cyclic B A A B).symm.trans a
  exact ⟨a,b,(cyclic B B A A).symm.trans b,(cyclic A B A B).symm⟩

theorem fourth_expand (A B : Sq ι) :
    ((A+B)^4).trace.re + ((A-B)^4).trace.re =
      2*((A^4).trace.re + moment A B) := by
  obtain ⟨a,b,c,d⟩ := rotations A B
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,a,b,c,d,Complex.add_re,Complex.sub_re,moment,u,v,w]
  ring

theorem fourth_k (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    k 4 (cq P Q) = (1 + moment (total 4 P Q) (bias 4 P Q))/8 := by
  have a := k_coordinates 4 P Q
  rw [fourth_expand,total_norm 4 (by decide) hp hq tr] at a
  linarith

omit [DecidableEq ι] in
theorem gram_nonneg (A : Sq ι) :
    0 ≤ (Aᴴ*A).trace.re ∧ ((Aᴴ*A).trace.re = 0 → A = 0) := by
  have h := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg
  exact ⟨h.1,fun e => trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext e h.2.symm)⟩

omit [DecidableEq ι] in
theorem commutator_trace (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B-B*A)ᴴ*(A*B-B*A)).trace.re = 2*(u A B-v A B) := by
  obtain ⟨a,b,c,d⟩ := rotations A B
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,a,c,d,Complex.sub_re,u,v]
  ring

omit [DecidableEq ι] in
theorem first_gap (ha : A.IsHermitian) (hb : B.IsHermitian) :
    v A B ≤ u A B ∧ (u A B = v A B → A*B = B*A) := by
  obtain ⟨a,b⟩ := gram_nonneg (A*B-B*A)
  rw [commutator_trace ha hb] at a b
  exact ⟨by linarith,fun eq => sub_eq_zero.mp (b (by rw [eq]; ring))⟩

theorem psd_factor (ha : A.PosSemidef) : ∃ U : Sq ι, Uᴴ*U = A := by
  let U := CFC.sqrt A
  have h : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact ⟨U,by rw [h.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self _ ha.nonneg⟩

theorem gram_between (hp : P.PosSemidef) (hq : Q.PosSemidef) (hb : B.IsHermitian) :
    0 ≤ (B*P*B*Q).trace.re ∧ ((B*P*B*Q).trace.re = 0 → P*B*Q = 0) := by
  obtain ⟨U,rfl⟩ := psd_factor hp
  obtain ⟨V,rfl⟩ := psd_factor hq
  have e : ((U*B*Vᴴ)ᴴ*(U*B*Vᴴ)).trace = (B*(Uᴴ*U)*B*(Vᴴ*V)).trace := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hb.eq]
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_comm _ V]
    simp only [Matrix.mul_assoc]
  obtain ⟨a,b⟩ := gram_nonneg (U*B*Vᴴ)
  rw [e] at a b
  refine ⟨a,fun z => ?_⟩
  rw [Matrix.mul_assoc Uᴴ U B,Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc (U*B),b z]
  simp

omit [DecidableEq ι] in
theorem mixed_trace (A B : Sq ι) :
    (B*(A+B)*B*(A-B)).trace.re = v A B - w B := by
  have a := (rotations A B).2.2.2
  have b : (B*B*B*A).trace = (B*A*B*B).trace :=
    (cyclic B B A B).symm.trans (cyclic B A B B).symm
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,trace_sub,trace_add,a,b,
    Complex.add_re,Complex.sub_re,v,w]
  ring

theorem second_gap (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (hb : B.IsHermitian) :
    w B ≤ v A B ∧ (v A B = w B → (A+B)*B*(A-B) = 0) := by
  obtain ⟨a,b⟩ := gram_between hp hn hb
  rw [mixed_trace] at a b
  exact ⟨sub_nonneg.mp a,fun e => b (sub_eq_zero.mpr e)⟩

omit [DecidableEq ι] in
theorem last_nonneg (hb : B.IsHermitian) : 0 ≤ w B := by
  simpa only [w,conjTranspose_mul,hb.eq,← Matrix.mul_assoc] using (gram_nonneg (B*B)).1

end FormalResearch.Quantum.Renyi
