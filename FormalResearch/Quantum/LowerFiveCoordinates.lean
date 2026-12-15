import FormalResearch.Quantum.LowerFiveExpand

/-!
# Two feasible pictures at order five

Write p=16K=1+5(x+y+z), d=x−y, e=y−z, with three trace
coordinates x ≥ y ≥ z ≥ 0. Keep just two quadratic constraints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def coordU (p d e : ℝ) := (p-1+10*d+5*e)/15

def point (p d e : ℝ) :=
  let U := coordU p d e
  U^2 ≤ U-d-e

structure Feasible (p d e : ℝ) : Prop where
  low : 1 ≤ p
  high : p ≤ 16
  dn : 0 ≤ d
  en : 0 ≤ e
  normal : point p d e
  swapped : point (16/p) (4*e/p) (4*d/p)

variable {p d e : ℝ}

theorem Feasible.dual (s : Feasible p d e) : Feasible (16/p) (4*e/p) (4*d/p) := by
  have hp : 0 < p := by linarith [s.low]
  refine ⟨(le_div_iff₀ hp).mpr (by linarith [s.high]),
    (div_le_iff₀ hp).mpr (by linarith [s.low]),
    div_nonneg (mul_nonneg (by norm_num) s.en) hp.le,
    div_nonneg (mul_nonneg (by norm_num) s.dn) hp.le,s.swapped,?_⟩
  rw [show 16/(16/p) = p by field_simp,show 4*(4*d/p)/(16/p) = d by field_simp; ring,
    show 4*(4*e/p)/(16/p) = e by field_simp; ring]
  exact s.normal

theorem swap_scalar {U V W p : ℝ} (hp : 0 < p) (e : p = 1+5*(U+V+W))
    (h : (2*(1+(U+V-3*W)))^2 ≤ 2*p*(2*(1+(-3*U+V+W)))) :
    point (16/p) (4*(V-W)/p) (4*(U-V)/p) := by
  have a : coordU (16/p) (4*(V-W)/p) (4*(U-V)/p) = (1+U+V-3*W)/p := by
    unfold coordU
    field_simp
    linarith
  unfold point
  rw [a]
  field_simp
  linarith

theorem swapped_bound (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (n : (A^5).trace.re = 1) (p : 0 < 1+5*five A B) :
    point (16/(1+5*five A B)) (4*(y A B-z A B)/(1+5*five A B))
      (4*(x A B-y A B)/(1+5*five A B)) := by
  let U := CFC.sqrt (A+B)
  let V := CFC.sqrt (A-B)
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have r : U*U = A+B := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have s : V*V = A-B := CFC.sqrt_mul_sqrt_self _ hn.nonneg
  have e := endpoint_cs (cq_pos hp hn) (off_hermitian a.isHermitian b.isHermitian)
  rw [dual_h,dual_x r s,dual_z r s,fifth_expand,expand_dual_x,expand_dual_z,n] at e
  exact swap_scalar p rfl e

theorem feasible (ha : A.PosSemidef) (hb : B.IsHermitian) (hp : (A+B).PosSemidef)
    (hn : (A-B).PosSemidef) (n : (A^5).trace.re = 1) :
    Feasible (1+5*five A B) (x A B-y A B) (y A B-z A B) := by
  have d := sub_nonneg.mpr (xy_order ha hb).1
  have e := sub_nonneg.mpr (yz_order ha.isHermitian hb hp hn).1
  have f := z_nonneg ha hb
  have h := endpoint_cs ha hb
  rw [n,one_mul] at h
  have t : 1 ≤ 1+5*five A B := by unfold five; linarith
  have s : 1+5*five A B ≤ 16 := by unfold five; nlinarith [sq_nonneg (x A B-1)]
  refine ⟨t,s,d,e,?_,swapped_bound hp hn n (by linarith)⟩
  unfold point
  rw [show coordU (1+5*five A B) (x A B-y A B) (y A B-z A B) = x A B by
    unfold coordU five; ring]
  linarith

end FormalResearch.Quantum.Renyi.Lower.Five
