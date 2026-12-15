import FormalResearch.Quantum.LowerBlock

/-!
# Two scalar constraints from a quantum input

Use p = 8K, d = u−v, e = v−w. Applying the strengthened trace
bound before and after the block swap gives a dual pair of
inequalities. No bound conjecture is used at either step.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def coordU (p d e : ℝ) := (p-1+3*d+e)/7

def point (p d e : ℝ) :=
  let U := coordU p d e
  2*U^2 + U*d ≤ 2*(U-d-e)

structure Feasible (p d e : ℝ) : Prop where
  low : 1 ≤ p
  high : p ≤ 8
  dn : 0 ≤ d
  en : 0 ≤ e
  normal : point p d e
  swapped : point (8/p) (2*e/p) (4*d/p)

variable {p d e : ℝ}

theorem Feasible.dual (s : Feasible p d e) : Feasible (8/p) (2*e/p) (4*d/p) := by
  have hp : 0 < p := by linarith [s.low]
  refine ⟨(le_div_iff₀ hp).mpr (by linarith [s.high]),
    (div_le_iff₀ hp).mpr (by linarith [s.low]),
    div_nonneg (mul_nonneg (by norm_num) s.en) hp.le,
    div_nonneg (mul_nonneg (by norm_num) s.dn) hp.le,s.swapped,?_⟩
  rw [show 8/(8/p) = p by field_simp,show 2*(4*d/p)/(8/p) = d by field_simp; ring,
    show 4*(2*e/p)/(8/p) = e by field_simp; ring]
  exact s.normal

theorem swap_scalar {U V W p : ℝ} (hp : 0 < p) (e : p = 1+4*U+2*V+W)
    (h : 2*(2*(1-W))^2 + 2*(1-W)*(2*(1-W)-2*(1-2*V+W)) ≤
      2*(2*p)*(2*(1-4*U+2*V+W))) :
    point (8/p) (2*(V-W)/p) (4*(U-V)/p) := by
  have a : coordU (8/p) (2*(V-W)/p) (4*(U-V)/p) = (1-W)/p := by
    unfold coordU
    field_simp
    linarith
  unfold point
  rw [a]
  field_simp
  subst p
  linarith

theorem swapped_bound (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (n : w A = 1) (p : 0 < 1+moment A B) :
    point (8/(1+moment A B)) (2*(v A B-w B)/(1+moment A B))
      (4*(u A B-v A B)/(1+moment A B)) := by
  let X := A+B
  let Y := A-B
  let U := CFC.sqrt X
  let V := CFC.sqrt Y
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have r : U*U = A+B := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have s : V*V = A-B := CFC.sqrt_mul_sqrt_self _ hn.nonneg
  have e := strengthened_moment (cq_pos hp hn) (off_hermitian a.isHermitian b.isHermitian)
  rw [dual_h,dual_u r s,dual_v r s,dual_w r s,expand_dual_h,expand_dual_u,
    expand_dual_v,expand_dual_w,n] at e
  exact swap_scalar p (by unfold moment; ring) e

theorem feasible (ha : A.PosSemidef) (hb : B.IsHermitian) (hp : (A+B).PosSemidef)
    (hn : (A-B).PosSemidef) (n : w A = 1) :
    Feasible (1+moment A B) (u A B-v A B) (v A B-w B) := by
  have d := sub_nonneg.mpr (first_gap ha.isHermitian hb).1
  have e := sub_nonneg.mpr (second_gap hp hn hb).1
  have f := last_nonneg hb
  have h := strengthened_moment ha hb
  rw [n] at h
  have un : 0 ≤ u A B := by linarith
  have ut : u A B ≤ 1 := by nlinarith [mul_nonneg un d]
  have lo : 1 ≤ 1+moment A B := by unfold moment; linarith
  refine ⟨lo,by unfold moment; linarith,d,e,?_,swapped_bound hp hn n (by linarith)⟩
  have q : coordU (1+moment A B) (u A B-v A B) (v A B-w B) = u A B := by
    unfold coordU moment
    ring
  unfold point
  rw [q]
  linarith

end FormalResearch.Quantum.Renyi.Lower
