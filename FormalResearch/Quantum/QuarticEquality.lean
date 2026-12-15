import FormalResearch.Quantum.RenyiSupport

/-!
# Equality in the fourth-order erasure bound

In the moment coordinates, flatness forces commutation and a cubic
identity. This yields a ternary observable, transported through support
normalization to the original branches. Conversely the three orthogonal
erasure sectors satisfy the cubic identity before and after rescaling.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem cubic_of_zero (ab : A*B = B*A) (z : (A+B)*B*(A-B) = 0) : Cubic A B := by
  have e : (A+B)*B*(A-B) = A^2 * B - B^3 := by
    simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.mul_sub]
    rw [Matrix.mul_assoc A B A,← ab,← Matrix.mul_assoc,
      Matrix.mul_assoc B B A,← ab,← Matrix.mul_assoc B A B,← ab]
    abel
  rw [e,sub_eq_zero] at z
  exact ⟨ab,z.symm⟩

theorem flat_cubic (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (h : Flat A B) : Cubic A B := by
  obtain ⟨le,k⟩ := first_gap ha.isHermitian hb
  obtain ⟨ge,d⟩ := second_gap hp hn hb
  unfold Flat at h
  have ab := k (by linarith)
  have z := d (by linarith)
  exact cubic_of_zero ab z

theorem cubic_flat (h : Cubic A B) : Flat A B := by
  have eq : B*B*B*B = A*A*B*B := by
    simpa only [pow_succ,pow_zero,Matrix.one_mul] using congrArg (fun Z => Z*B) h.2
  rw [Flat,u,w,eq]

theorem split_cubic (s : ErasureSplit A B) : Cubic A B := by
  obtain ⟨X,Y,Z,⟨hx,hy,hz,xy,xz,yz⟩,rfl,rfl⟩ := s
  have yx := perp_reverse hx.isHermitian hy.isHermitian xy
  have zx := perp_reverse hx.isHermitian hz.isHermitian xz
  have zy := perp_reverse hy.isHermitian hz.isHermitian yz
  constructor
  · show (X+Y+Z)*(X-Y) = (X-Y)*(X+Y+Z)
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,xy,yx,xz,zx,yz,zy]
    abel
  have e : (X-Y)^2 = X*X+Y*Y := by
    simp only [sq,Matrix.mul_sub,Matrix.sub_mul,xy,yx]
    abel
  have f : (X+Y+Z)^2 = X*X+Y*Y+Z*Z := by
    simp only [sq,Matrix.add_mul,Matrix.mul_add,xy,yx,xz,zx,yz,zy]
    abel
  rw [pow_succ,e,f,Matrix.add_mul _ (Z*Z),Matrix.mul_assoc Z Z,Matrix.mul_sub Z X Y,
    zx,zy,sub_zero,Matrix.mul_zero,add_zero]

theorem rescale_cubic (h : Cubic A B) (t : ℝ) :
    let U := value t A
    Cubic (U*A*U) (U*B*U) := by
  let U := value t A
  have x : Commute U A := value_self _ _
  have y : Commute U B := h.1.cfc_real _
  have e : U*A*U = U^2*A := by rw [Matrix.mul_assoc,x.symm.eq,← Matrix.mul_assoc,sq]
  have f : U*B*U = U^2*B := by rw [Matrix.mul_assoc,y.symm.eq,← Matrix.mul_assoc,sq]
  change Cubic (U*A*U) (U*B*U)
  rw [e,f]
  have a := x.pow_left 2
  have b := y.pow_left 2
  refine ⟨((Commute.refl _).mul_left a.symm).mul_right (b.mul_left h.1),?_⟩
  rw [a.mul_pow,b.mul_pow,h.2,← Matrix.mul_assoc ((U^2)^2*A^2) (U^2) B,
    Matrix.mul_assoc ((U^2)^2) (A^2) (U^2),(a.pow_right 2).symm.eq,
    ← Matrix.mul_assoc ((U^2)^2) (U^2) (A^2),← pow_succ,Matrix.mul_assoc]

theorem to_original {m : ℕ} (hm₀ : 0 < m) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (h : Cubic (total m P Q) (bias m P Q)) : ErasureExperiment P Q := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd m hp hq
  obtain ⟨T,ht,t3,td⟩ := to_ternary a b c d h
  let A := total m P Q
  let B := bias m P Q
  let M := P+Q
  let D := P-Q
  let R := value (-(exponent m)) M
  have ta : Commute T A := ternary_commute a.isHermitian b ht td
  have atM : A^m = M := sandwich_scale (hp.add hq) hm₀
  have mt : Commute M T := atM ▸ ta.symm.pow_left m
  have rt : Commute R T := mt.cfc_real _
  have hm := hp.add hq
  have hd := hp.isHermitian.sub hq.isHermitian
  have ra : R*A*R = M := total_recover hm _
  have rb : R*B*R = D := undo hm hd (branches hp hq).1 (branches hp hq).2 _
  have done : M*T = D := by
    calc
      _ = R*A*R*T := by rw [ra]
      _ = R*B*R := by rw [Matrix.mul_assoc,rt.eq,← Matrix.mul_assoc,Matrix.mul_assoc R A,td]
      _ = _ := rb
  exact erasure_experiment_iff.mpr (QuantumErasure.split ⟨T,ht,t3,done⟩ hm hd)

theorem flat_original (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (h : Flat (total 4 P Q) (bias 4 P Q)) : ErasureExperiment P Q := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 4 hp hq
  exact to_original (by decide : 0 < 4) hp hq (flat_cubic a b c d h)

theorem flat_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Flat (total 4 P Q) (bias 4 P Q) ↔ ErasureExperiment P Q := by
  refine ⟨flat_original hp hq,fun h => ?_⟩
  exact cubic_flat (rescale_cubic (split_cubic (erasure_experiment_iff.mp h)) (exponent 4))

theorem erasure_four_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    entropy 4 (cq (xorZero P Q R S) (xorOne P Q R S)) =
      bec 4 (scalar 4 (cq P Q)) (scalar 4 (cq R S)) ↔
      ErasureExperiment P Q ∨ ErasureExperiment R S := by
  rw [← flat_iff hp hq,← flat_iff hr hs]
  exact (binary_xor_four hp hq tp hr hs tr).2.2.2

end FormalResearch.Quantum.Renyi
