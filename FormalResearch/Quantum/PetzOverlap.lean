import FormalResearch.Quantum.PetzPure

/-!
# A two-vector Gram calculation

The m-th trace power of a sum of two unit-vector projectors only
requires the overlap. Tensor products multiply the overlaps.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem mirror_power (c : ℝ) (m : ℕ) :
    (mat 1 c c 1)^m =
    let x := (1+c)^m
    let y := (1-c)^m
    mat ((x+y)/2) ((x-y)/2) ((x-y)/2) ((x+y)/2) := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mat]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [pow_succ,ih,mat_mul,pow_succ,pow_succ]
    congr 1 <;> ring

def duo (v w : ι → ℂ) : Matrix ι (Fin 2) ℂ := Matrix.of (fun i j => ![v i,w i] j)

omit [DecidableEq ι] [Fintype ι] in
theorem duo_outer (v w : ι → ℂ) : duo v w*(duo v w)ᴴ = ray v + ray w := by
  ext i j
  simp [mul_apply,duo,Fin.sum_univ_two,ray,vecMulVec_apply]

structure Overlap (v w : ι → ℂ) (c : ℝ) : Prop where
  left : star v ⬝ᵥ v = 1
  right : star w ⬝ᵥ w = 1
  cross : star v ⬝ᵥ w = c
  rev : star w ⬝ᵥ v = c

variable {v w : ι → ℂ} {u t : κ → ℂ} {c d : ℝ}

omit [DecidableEq ι] in
theorem Overlap.gram (h : Overlap v w c) : (duo v w)ᴴ*duo v w = mat 1 c c 1 := by
  obtain ⟨a,b,f,g⟩ := h
  simp [dotProduct] at a b f g
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply,duo,mat,a,b,f,g]

theorem Overlap.trace (h : Overlap v w c) (hm : 0 < m) :
    ((ray v + ray w)^m).trace.re = (1+c)^m+(1-c)^m := by
  rw [← duo_outer,Six.gram_trace _ hm,h.gram,mirror_power,mat_trace,Complex.ofReal_re]
  ring

def joint (v : ι → ℂ) (u : κ → ℂ) := fun i : ι × κ => v i.1 * u i.2

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] in
theorem joint_ray (v : ι → ℂ) (u : κ → ℂ) :
    ray v ⊗ₖ ray u = ray (joint v u) := by
  ext i j
  simp [ray,joint,vecMulVec_apply]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem joint_dot (v w : ι → ℂ) (u t : κ → ℂ) :
    star (joint v u) ⬝ᵥ joint w t = (star v ⬝ᵥ w) * (star u ⬝ᵥ t) := by
  simp only [dotProduct,joint,Pi.star_apply,star_mul,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem Overlap.joint (h : Overlap v w c) (g : Overlap u t d) :
    Overlap (joint v u) (joint w t) (c*d) := by
  constructor <;> rw [joint_dot] <;> simp [h.left,h.right,h.cross,h.rev,g.left,g.right,g.cross,g.rev]

omit [DecidableEq ι] in
theorem Overlap.flip (h : Overlap v w c) : Overlap w v c :=
  ⟨h.right,h.left,h.rev,h.cross⟩

end FormalResearch.Quantum.Renyi.Petz
