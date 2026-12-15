import FormalResearch.Quantum.LowerSixExact

/-!
# Orthogonal rectangular Gram blocks

For positive integer powers the two rectangular Gram products
have the same trace. Orthogonal column ranges split these traces
additively. No support choices are needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def top (X : Sq ι) : Matrix (ι ⊕ ι) ι ℂ :=
  Matrix.of (fun i j => Sum.elim (fun a => X a j) (fun _ => 0) i)
def bot (X : Sq ι) : Matrix (ι ⊕ ι) ι ℂ :=
  Matrix.of (fun i j => Sum.elim (fun _ => 0) (fun a => X a j) i)

section
omit [DecidableEq ι]

theorem rows_left (A B : Sq ι) :
    (top A)ᴴ*top B = Aᴴ*B ∧ (bot A)ᴴ*bot B = Aᴴ*B ∧
    (top A)ᴴ*bot B = 0 ∧ (bot A)ᴴ*top B = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;>
    simp [mul_apply,top,bot,Fintype.sum_sum_type]

theorem rows_right (ha : A.IsHermitian) (hb : B.IsHermitian) :
    top A*(top A)ᴴ + bot B*(bot B)ᴴ = cq (A*A) (B*B) ∧
    top A*(bot B)ᴴ + bot B*(top A)ᴴ = off A B := by
  have a : ∀ i j, star (A j i) = A i j := fun i j => congrArg (fun X => X i j) ha.eq
  have b : ∀ i j, star (B j i) = B i j := fun i j => congrArg (fun X => X i j) hb.eq
  constructor <;> ext i j <;> cases i <;> cases j <;>
    simp [mul_apply,top,bot,cq,off,a,b]

end

theorem gram_trace (X : Matrix ι κ ℂ) {m : ℕ} (hm : 0 < m) :
    ((X*Xᴴ)^m).trace = ((Xᴴ*X)^m).trace := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have e (k : ℕ) : (X*Xᴴ)^k * X = X*(Xᴴ*X)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ X,ih,Matrix.mul_assoc]
  rw [pow_succ,← Matrix.mul_assoc,e,trace_mul_cycle,pow_succ']

theorem orth_power (p : A*B = 0) (q : B*A = 0) {m : ℕ} (hm : 0 < m) :
    (A+B)^m = A^m+B^m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),ih,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      ← pow_succ,← pow_succ]
    simp only [pow_succ,Matrix.mul_assoc,p,q,Matrix.mul_zero,add_zero,zero_add]

theorem orth_trace (X Y : Matrix ι κ ℂ) (e : Xᴴ*Y = 0) {m : ℕ} (hm : 0 < m) :
    ((X*Xᴴ+Y*Yᴴ)^m).trace = ((Xᴴ*X)^m).trace + ((Yᴴ*Y)^m).trace := by
  have f : Yᴴ*X = 0 := by
    simpa using congrArg (fun Z => Zᴴ) e
  have a : X*Xᴴ*(Y*Yᴴ) = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc X,e]; simp
  have b : Y*Yᴴ*(X*Xᴴ) = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc Y,f]; simp
  rw [orth_power a b hm,trace_add,gram_trace X hm,gram_trace Y hm]


end FormalResearch.Quantum.Renyi.Lower.Six
