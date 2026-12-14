import FormalResearch.Quantum.Whitening
import FormalResearch.Quantum.JointResolvent

/-!
# Pointwise spectral probability law

The averaging parameter u is fixed here. Simultaneous diagonalization
is applied to the two Sylvester pencils, not to M and D. One probability
vector and one set of abscissae work for every attenuation t ∈ (-1,1).
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable {A B : Sq κ} {M D : Sq ι} {u t : ℝ}

theorem Whitening.weak_bound (w : Whitening A B) (hp : (A+B).PosSemidef)
    (hm : (A-B).PosSemidef) (i : κ) : w.frame.b i ∈ Set.Icc (-1:ℝ) 1 := by
  have l := hp.conjTranspose_mul_mul_same w.V
  have r := hm.conjTranspose_mul_mul_same w.V
  rw [Matrix.mul_add,Matrix.add_mul,w.first,w.second] at l
  rw [Matrix.mul_sub,Matrix.sub_mul,w.first,w.second] at r
  have a := (Complex.nonneg_iff.mp (l.diag_nonneg (i:=i))).1
  have b := (Complex.nonneg_iff.mp (r.diag_nonneg (i:=i))).1
  simp at a b
  change -1 ≤ w.b i ∧ w.b i ≤ 1
  constructor <;> linarith

theorem Whitening.slice_psd (w : Whitening A B) (i : κ) : (w.frame.W i).PosSemidef := by
  have p := posSemidef_conjTranspose_mul_self (single i i 1 : Sq κ)
  rw [conjTranspose_single,star_one,single_mul_single_same,one_mul] at p
  exact p.mul_mul_conjTranspose_same w.V

def Frame.mass (f : Frame A B) (z : κ → ℂ) (i : κ) :=
  (star z ⬝ᵥ f.W i *ᵥ z).re

theorem Whitening.mass_nonneg (w : Whitening A B) (z : κ → ℂ) (i : κ) :
    0 ≤ w.frame.mass z i :=
  (Complex.nonneg_iff.mp ((w.slice_psd i).dotProduct_mulVec_nonneg z)).1

theorem Frame.mass_sum (f : Frame A B) (z : κ → ℂ) :
    ∑ i, f.mass z i = inverseForm A z := by
  unfold inverseForm
  rw [← f.total,sum_mulVec,dotProduct_sum,Complex.re_sum]
  rfl

theorem Frame.project (f : Frame A B) (ha : A.PosDef) (i : κ) :
    f.W i * B = f.b i • (f.W i * A) := by
  have eq : f.W i * B * A⁻¹ = f.b i • f.W i := by
    rw [← f.total,Finset.mul_sum]
    simp only [f.bij,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have h := congrArg (fun T => T*A) eq
  rwa [Matrix.mul_assoc (f.W i * B),left_inverse ha,Matrix.mul_one,Matrix.smul_mul] at h

theorem Frame.move (f : Frame A B) (i : κ) (x y : κ → ℂ) :
    (star x ⬝ᵥ f.W i *ᵥ y).re = (star y ⬝ᵥ f.W i *ᵥ x).re := by
  rw [dotProduct_mulVec,← f.self i,← star_mulVec,real_pair_flip,f.self]

theorem Frame.mass_square (f : Frame A B) (ha : A.PosDef) (y : κ → ℂ) (i : κ) :
    f.mass (B *ᵥ y) i = (f.b i)^2 * f.mass (A *ᵥ y) i := by
  have h : f.W i *ᵥ B *ᵥ y = f.b i • (f.W i *ᵥ A *ᵥ y) := by
    rw [mulVec_mulVec,f.project ha,smul_mulVec,mulVec_mulVec]
  unfold mass
  rw [h,dotProduct_smul,Complex.smul_re,f.move,h,dotProduct_smul,Complex.smul_re,
    smul_eq_mul,smul_eq_mul]
  ring

theorem denom_pos {x t : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1)
    (ht : t ∈ Set.Ioo (-1:ℝ) 1) : 0 < 1+t*x := by
  rcases le_total 0 t with h|h
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 h,ht.2]
  · nlinarith [mul_le_mul_of_nonpos_left hx.2 h,ht.1]

theorem Frame.resolvent_law (f : Frame A B) (ha : A.PosDef)
    (hb : ∀ i, f.b i ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Ioo (-1:ℝ) 1) (z : κ → ℂ) :
    inverseForm (A+t • B) z = ∑ i, f.mass z i / (1+t*f.b i) := by
  unfold inverseForm
  rw [f.inverse_sum ha (fun i => (denom_pos (hb i) ht).ne'),sum_mulVec,dotProduct_sum,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl

def pencilOf (u : ℝ) (M : Sq ι) := pencil u M M

omit [Fintype ι] in
theorem pencilOf_tilt (u t : ℝ) (M D : Sq ι) :
    pencilOf u (M+t • D) = pencilOf u M + t • pencilOf u D := by
  unfold pencilOf pencil
  rw [kronecker_add,transpose_add,transpose_smul,add_kronecker,kronecker_smul,
    smul_kronecker,smul_add,smul_add,smul_add,smul_comm (1-u) t,smul_comm u t]
  abel

theorem pencilOf_psd (hu : u ∈ Set.Icc (0:ℝ) 1) (h : M.PosSemidef) :
    (pencilOf u M).PosSemidef := by
  have one : (1 : Sq ι).PosSemidef := PosSemidef.one
  exact ((one.kronecker h).smul (sub_nonneg.mpr hu.2)).add
    ((h.transpose.kronecker one).smul hu.1)

theorem pencilOf_identity (u : ℝ) (M : Sq ι) :
    pencilOf u M *ᵥ vec (1 : Sq ι) = vec M := by
  unfold pencilOf
  rw [pencil_action,Matrix.mul_one,Matrix.one_mul,← add_smul,sub_add_cancel,one_smul]

theorem pencilOf_bd (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : (M+D).PosSemidef)
    (hn : (M-D).PosSemidef) :
    (pencilOf u M+pencilOf u D).PosSemidef ∧
    (pencilOf u M-pencilOf u D).PosSemidef := by
  have p := pencilOf_tilt u 1 M D
  have n := pencilOf_tilt u (-1) M D
  simp only [one_smul] at p
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at n
  rw [← p,← n]
  exact ⟨pencilOf_psd hu hp,pencilOf_psd hu hn⟩

structure PointLaw (u : ℝ) (M D : Sq ι) where
  x : ι × ι → ℝ
  p : ι × ι → ℝ
  range : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1
  nonneg : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1
  marginal : ∀ t ∈ Set.Ioo (-1:ℝ) 1,
    metricAt u (M+t • D) M = ∑ i, p i/(1+t*x i)
  contrast : ∀ t ∈ Set.Ioo (-1:ℝ) 1,
    metricAt u (M+t • D) D = ∑ i, (x i)^2*p i/(1+t*x i)

theorem point_law (hu : u ∈ Set.Icc (0:ℝ) 1) (hm : M.PosDef) (tr : M.trace = 1)
    (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef) :
    Nonempty (PointLaw u M D) := by
  have hq : (pencilOf u M).PosDef := pencil_pos hu hm hm
  obtain ⟨p,n⟩ := pencilOf_bd hu hp hn
  have hd : (pencilOf u D).IsHermitian := by
    have eq := p.isHermitian.eq
    rw [conjTranspose_add,hq.isHermitian.eq] at eq
    exact add_left_cancel eq
  obtain ⟨w⟩ := whitening_exists hq hd
  let f := w.frame
  have bound : ∀ i, f.b i ∈ Set.Icc (-1:ℝ) 1 := w.weak_bound p n
  refine ⟨f.b,f.mass (vec M),bound,w.mass_nonneg _,?_,?_,?_⟩
  · rw [f.mass_sum]
    unfold inverseForm
    have sol : (pencilOf u M)⁻¹ *ᵥ vec M = vec (1 : Sq ι) := by
      have e := solve_inv hq (vec (1 : Sq ι))
      rwa [pencilOf_identity] at e
    rw [sol,star_vec_dotProduct_vec,hm.isHermitian.eq,Matrix.mul_one,tr,Complex.one_re]
  · intro t ht
    change inverseForm (pencilOf u (M+t • D)) (vec M) = _
    rw [pencilOf_tilt,f.resolvent_law hq bound ht]
  · intro t ht
    change inverseForm (pencilOf u (M+t • D)) (vec D) = _
    rw [pencilOf_tilt,f.resolvent_law hq bound ht]
    apply Finset.sum_congr rfl
    intro i _
    have eq := f.mass_square hq (vec (1 : Sq ι)) i
    rw [pencilOf_identity,pencilOf_identity] at eq
    rw [eq]


end FormalResearch.Quantum.Erasure
