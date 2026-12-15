import FormalResearch.Quantum.SevenSide

/-!
# An involution of the three seventh-order prices

Normalize the doubled matrices directly. The price triple
(p,q,r) becomes (64/p,64/q,64r/(pq)), including at the endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open Six (diagDual biasDual dual_sign_prices dual_tensor_prices)

def scale (p : ℝ) := (1/(2*p)) ^ (1/7:ℝ)
def dualA (A B : Sq ι) (p : ℝ) := scale p • diagDual A B
def dualB (A B : Sq ι) (p : ℝ) := scale p • biasDual A B

variable {p q r x y : ℝ}

theorem scale_pos (a : 0 < p) : 0 < scale p := by unfold scale; positivity

theorem scale_seven (a : 0 < p) : scale p ^ 7 = 1/(2*p) := by
  rw [scale,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem mass_smul (A B : Sq ι) (z : ℝ) :
    mass (z • A) (z • B) = z^7 * mass A B := by
  rw [mass,← smul_add,← smul_sub,smul_pow,smul_pow,trace_smul,trace_smul,
    Complex.smul_re,Complex.smul_re,mass,mul_add]
  rfl

theorem Side.dual (s : Side A B p) : Side (dualA A B p) (dualB A B p) (64/p) := by
  let U := CFC.sqrt (A+B)
  let V := CFC.sqrt (A-B)
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have g : U*U = A+B := CFC.sqrt_mul_sqrt_self _ s.plus.nonneg
  have f : V*V = A-B := CFC.sqrt_mul_sqrt_self _ s.minus.nonneg
  obtain ⟨i,j⟩ := Five.dual_signs a.isHermitian b.isHermitian g f
  have l := scale_pos s.pos
  have hp := s.pos
  have u := ((cq_pos s.plus s.minus).smul l.le).isHermitian
  have v := contrast_hermitian u (show (dualA A B p+dualB A B p).IsHermitian by
    rw [dualA,dualB,← smul_add]
    exact (i.smul l.le).isHermitian)
  refine ⟨u,v,?_,?_,?_,?_⟩
  · rw [dualA,dualB,← smul_add]
    exact i.smul l.le
  · rw [dualA,dualB,← smul_sub]
    exact j.smul l.le
  · have e : ((diagDual A B)^7).trace.re = 2*p := by
      have t : (diagDual A B)^7 = cq ((A+B)^7) ((A-B)^7) :=
        fromBlocks_diagonal_pow _ _ _
      rw [t,cq_trace,trace_add,Complex.add_re]
      exact s.priceEq
    rw [dualA,smul_pow,trace_smul,Complex.smul_re,smul_eq_mul,e,scale_seven hp]
    field_simp
  · have e : mass (diagDual A B) (biasDual A B) = 2*2^7*(A^7).trace.re :=
      dual_sign_prices a.isHermitian b.isHermitian g f (by decide)
    rw [dualA,dualB,mass_smul,e,s.norm,scale_seven hp]
    field_simp
    norm_num

theorem Joint.dual (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) :
    Joint (dualA A B p) (dualB A B p) (dualA N E q) (dualB N E q) (64*r/(p*q)) := by
  have i : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sq ι},
      A.PosSemidef → (CFC.sqrt A).IsHermitian :=
    fun h => (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have g := dual_tensor_prices (i s.plus) (i s.minus) (i t.plus) (i t.minus)
    (CFC.sqrt_mul_sqrt_self _ s.plus.nonneg) (CFC.sqrt_mul_sqrt_self _ s.minus.nonneg)
    (CFC.sqrt_mul_sqrt_self _ t.plus.nonneg) (CFC.sqrt_mul_sqrt_self _ t.minus.nonneg)
    (by decide : 0 < 7)
  have e : mass (diagDual A B ⊗ₖ diagDual N E) (biasDual A B ⊗ₖ biasDual N E) =
      2*2^7*mass (A ⊗ₖ N) (B ⊗ₖ E) := g
  unfold Joint at u ⊢
  have hp := s.pos
  have hq := t.pos
  rw [dualA,dualA,dualB,dualB,smul_kronecker,smul_kronecker,
    kronecker_smul,kronecker_smul,mass_smul,mass_smul,e,u,scale_seven hp,scale_seven hq]
  field_simp
  ring

theorem Side.range (s : Side A B p) : 1 ≤ p ∧ p ≤ 64 := by
  have i := (le_div_iff₀ s.pos).mp s.dual.low
  exact ⟨s.low,by simpa using i⟩

theorem Side.recover (s : Side A B p) : Side A B (h (pick p)) := by
  rw [(pick_spec s.range.1 s.range.2).2.2]
  exact s


end FormalResearch.Quantum.Renyi.Lower.Seven
