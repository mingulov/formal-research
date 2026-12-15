import FormalResearch.Quantum.PencilKernels

/-!
# Necessity of a ternary erasure observable

An erasure pair carries a Hermitian observable T with spectrum in
{−1,0,1} such that M T = D. If M,D are Hermitian then T commutes with M.
Thus on the two nonzero sectors the bit is known and on the remaining
sector it is fair. The prior need not be fair.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D X Y : Sq ι} {N E : Sq κ}

def QuantumErasure (M D : Sq ι) : Prop :=
  ∃ T : Sq ι, T.IsHermitian ∧ T*T*T = T ∧ M*T = D

omit [DecidableEq ι] in
theorem ternary_commute {T : Sq ι} (hm : M.IsHermitian) (hd : D.IsHermitian)
    (ht : T.IsHermitian) (e : M*T = D) : T*M = M*T := by
  have v := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,ht.eq,hm.eq,hd.eq] at v
  exact v.trans e.symm

omit [DecidableEq ι] [Fintype ι] in
theorem contrast_hermitian (hm : M.IsHermitian) (hp : (M+D).IsHermitian) :
    D.IsHermitian := by
  have v := hp.eq
  rw [conjTranspose_add,hm.eq] at v
  exact add_left_cancel v

omit [DecidableEq ι] in
private theorem self_adjoint_piece (hx : (X+Y)*X = X) (hy : (X+Y)*Y = -Y)
    (hc : (X+Y)*Xᴴ = Xᴴ) : X.IsHermitian := by
  have h : X*Xᴴ - Y*Xᴴ = Xᴴ := by
    calc
      _ = ((X+Y)*X + (X+Y)*Y)*Xᴴ := by rw [hx,hy,sub_eq_add_neg,Matrix.add_mul,Matrix.neg_mul]
      _ = Xᴴ := by rw [← Matrix.mul_add,Matrix.mul_assoc,hc,hc]
  rw [Matrix.add_mul] at hc
  rw [sub_eq_add_neg] at h
  have e : -(Y*Xᴴ) = Y*Xᴴ := add_left_cancel (h.trans hc.symm)
  have z : Y*Xᴴ = 0 := by
    apply Matrix.ext
    intro i j
    exact neg_eq_self.mp (congrArg (fun A => A i j) e)
  rw [z,add_zero] at hc
  have v := (isHermitian_mul_conjTranspose_self X).eq
  rw [hc,conjTranspose_conjTranspose] at v
  exact v.symm

theorem ternary_of_kernels (hm : M.PosDef) (hd : D.IsHermitian) (e : M*(X+Y) = D)
    (xl : (M-D)*X = 0) (xr : X*(M-D) = 0) (yl : (M+D)*Y = 0) (yr : Y*(M+D) = 0) :
    QuantumErasure M D := by
  have cancel {A B : Sq ι} (v : M*A = M*B) : A = B := by
    have r := congrArg (fun U => M⁻¹*U) v
    simpa only [← Matrix.mul_assoc,left_inverse hm,Matrix.one_mul] using r
  have f {A : Sq ι} (v : (M-D)*A = 0) : (X+Y)*A = A := by
    apply cancel
    rw [← Matrix.mul_assoc,e]
    rw [Matrix.sub_mul,sub_eq_zero] at v
    exact v.symm
  have g {B : Sq ι} (v : (M+D)*B = 0) : (X+Y)*B = -B := by
    apply cancel
    rw [← Matrix.mul_assoc,e,Matrix.mul_neg]
    rw [Matrix.add_mul,add_comm] at v
    exact eq_neg_of_add_eq_zero_left v
  have fx := f xl
  have gy := g yl
  have hx : X.IsHermitian := self_adjoint_piece fx gy (f (by
    have h := congrArg Matrix.conjTranspose xr
    rwa [conjTranspose_mul,conjTranspose_sub,hm.isHermitian.eq,hd.eq,conjTranspose_zero] at h))
  have hy : (-Y).IsHermitian := by
    apply self_adjoint_piece (Y:=-X)
    · rw [← neg_add,add_comm Y X,Matrix.neg_mul,Matrix.mul_neg,neg_neg,gy]
    · rw [← neg_add,add_comm Y X,Matrix.neg_mul,Matrix.mul_neg,neg_neg,neg_neg,fx]
    · have h := congrArg Matrix.conjTranspose yr
      rw [conjTranspose_mul,conjTranspose_add,hm.isHermitian.eq,hd.eq,conjTranspose_zero] at h
      rw [← neg_add,add_comm Y X,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,g h]
  have hy' : Y.IsHermitian := by simpa only [neg_neg] using hy.neg
  refine ⟨X+Y,hx.add hy',?_,e⟩
  rw [Matrix.mul_assoc,Matrix.mul_add (X+Y) X Y,fx,gy,Matrix.mul_add,fx,
    Matrix.mul_neg,gy,neg_neg]

theorem UniformAvg.gap_ternary (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (eq : m.momentGap p = 0) : QuantumErasure M D := by
  obtain ⟨X,Y,e,xl,xr,yl,yr⟩ := m.gap_kernels p hm hp hn eq
  exact ternary_of_kernels hm (contrast_hermitian hm.isHermitian hp.isHermitian) e xl xr yl yr

theorem support_rigidity
    (hm : M.PosDef) (tm : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosDef) (tn : N.trace = 1) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (eq : deficit M D * deficit N E = log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E)) :
    QuantumErasure M D ∨ QuantumErasure N E := by
  let p : Laws M D := fun _ hu => Classical.choice (point_law hu hm tm hp hn)
  let q : Laws N E := fun _ hu => Classical.choice (point_law hu ha tn hb hc)
  obtain ⟨m⟩ := uniform_exists
  exact (m.equality_gap p q hm tm hp hn ha hb hc eq).imp
    (m.gap_ternary p hm hp hn) (m.gap_ternary q ha hb hc)

end FormalResearch.Quantum.Erasure
