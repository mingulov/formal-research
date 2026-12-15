import FormalResearch.Quantum.PetzCNOT

/-!
# The inverse of the powered channel transform

Map an arbitrary Petz input back to a sandwiched input. The exponents
cancel only on support, which suffices for both subnormalized blocks.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


structure State (P Q : Sq ι) : Prop where
  left : P.PosSemidef
  right : Q.PosSemidef
  norm : (P+Q).trace = 1

variable {m : ℕ} {u : ℝ} {C D : Sq κ}

structure Match (m : ℕ) (P Q A B : Sq ι) (u : ℝ) : Prop where
  petz : State P Q
  down : State A B
  pos : 0 < u
  zero : sandwich m (A+B) A = u • root m P
  one : sandwich m (A+B) B = u • root m Q

def weight (m : ℕ) (c : ℝ) := (1/c)^(1/(m:ℝ))

theorem weight_pos {c : ℝ} (hc : 0 < c) (m : ℕ) : 0 < weight m c := by
  unfold weight
  positivity

theorem weight_power {c : ℝ} (hc : 0 < c) (hm : 0 < m) : weight m c ^ m = 1/c := by
  rw [weight,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
    Real.rpow_one]

def liftBlock (m : ℕ) (A P : Sq ι) :=
  value (shift m) A * P * value (shift m) A

theorem lift_pos (m : ℕ) (A : Sq ι) (hp : P.PosSemidef) :
    (liftBlock m A P).PosSemidef := by
  have t := hp.conjTranspose_mul_mul_same (value (shift m) A)
  rwa [(value_hermitian _ _).eq] at t

theorem lift_sum (hm : 0 < m) (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    liftBlock m (P+Q) P + liftBlock m (P+Q) Q = (P+Q)^m := by
  rw [liftBlock,liftBlock,← Matrix.add_mul,← Matrix.mul_add,shift_power (hp.add hq) hm]

theorem lift_cancel (hm : 0 < m) (ha : A.PosSemidef) (hp : P.PosSemidef)
    (le : (A-P).PosSemidef) : sandwich m (A^m) (liftBlock m A P) = P := by
  rw [sandwich,liftBlock,inverse_shift ha hm]
  exact undo ha hp.isHermitian (ha.add hp) le _

def lifted (m : ℕ) (P Q : Sq ι) :=
  let c := weight m (cost m P Q)
  let U := c • root m P
  let V := c • root m Q
  (liftBlock m (U+V) U,liftBlock m (U+V) V)

theorem lifted_match (hm : 0 < m) (s : State P Q) :
    Match m P Q (lifted m P Q).1 (lifted m P Q).2 (weight m (cost m P Q)) := by
  let c := weight m (cost m P Q)
  let U := c • root m P
  let V := c • root m Q
  have g : 0 < cost m P Q := cost_pos hm s.left s.right s.norm
  have d : 0 < c := weight_pos g m
  have i : U.PosSemidef := (root_positive s.left m).smul d.le
  have j : V.PosSemidef := (root_positive s.right m).smul d.le
  have l := lift_sum hm i j
  have e : ((U+V)^m).trace = 1 := by
    have r := trace_real (((root_positive s.left m).add (root_positive s.right m)).pow m).trace_nonneg
    unfold U V
    rw [← smul_add,smul_pow,trace_smul,← r]
    change c^m • ((cost m P Q:ℝ):ℂ) = 1
    rw [Complex.real_smul,← Complex.ofReal_mul,show c^m = 1/cost m P Q from weight_power g hm,
      div_mul_cancel₀ _ g.ne',Complex.ofReal_one]
  refine ⟨s,⟨lift_pos m _ i,lift_pos m _ j,(congrArg Matrix.trace l).trans ?_⟩,d,?_,?_⟩
  · exact e
  · dsimp only [lifted]
    rw [l]
    exact lift_cancel hm (i.add j) i (by rw [add_sub_cancel_left]; exact j)
  · dsimp only [lifted]
    rw [l]
    exact lift_cancel hm (i.add j) j (by rw [add_sub_cancel_right]; exact i)


end FormalResearch.Quantum.Renyi.Petz
