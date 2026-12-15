import FormalResearch.Quantum.PetzMinimum

/-!
# Finite-dimensional obstruction from the erasure sectors

A family of nonzero pairwise orthogonal positive blocks needs at least
one register dimension per block. Pick one column from each support.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


omit [DecidableEq ι] in
theorem nonzero_square_entry (hp : P.PosSemidef) (nz : P ≠ 0) :
    ∃ i : ι, (P*P) i i ≠ 0 := by
  by_contra! h
  have g : (Pᴴ*P).trace = 0 := by
    rw [hp.isHermitian.eq]
    simp [Matrix.trace,h]
  exact nz (Matrix.conjTranspose_mul_self_eq_zero.mp
    ((Matrix.posSemidef_conjTranspose_mul_self P).trace_eq_zero_iff.mp g))

omit [DecidableEq ι] in
theorem orth_size {μ : Type} [Fintype μ] [DecidableEq μ] (f : μ → Sq ι)
    (pos : ∀ i, (f i).PosSemidef) (nz : ∀ i, f i ≠ 0)
    (zero : ∀ i j, i ≠ j → f i * f j = 0) :
    Fintype.card μ ≤ Fintype.card ι := by
  choose k h using (fun i => nonzero_square_entry (pos i) (nz i))
  let X : Matrix ι μ ℂ := Matrix.of (fun a i => f i a (k i))
  let Y : Matrix μ ι ℂ := Matrix.of (fun i a => ((f i*f i) (k i) (k i))⁻¹ * f i (k i) a)
  have e : Y*X = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Y,X,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
    change ((f i*f i) (k i) (k i))⁻¹ * (f i*f j) (k i) (k j) = _
    by_cases q : i=j
    · subst j
      rw [inv_mul_cancel₀ (h i),Matrix.one_apply_eq]
    · rw [zero i j q,Matrix.zero_apply,mul_zero,Matrix.one_apply_ne q]
  have z := (Matrix.rank_mul_le_left Y X).trans (Matrix.rank_le_card_width Y)
  rwa [e,Matrix.rank_one] at z

omit [DecidableEq ι] in
theorem three_sectors {C : Sq ι} (h : OrthogonalStates A B C)
    (a : A ≠ 0) (b : B ≠ 0) (c : C ≠ 0) : 3 ≤ Fintype.card ι := by
  obtain ⟨i,j,k,p,q,r⟩ := h
  have d := perp_reverse i.isHermitian j.isHermitian p
  have e := perp_reverse i.isHermitian k.isHermitian q
  have g := perp_reverse j.isHermitian k.isHermitian r
  change Fintype.card (Fin 3) ≤ _
  apply orth_size ![A,B,C]
  · intro l
    fin_cases l <;> simp [i,j,k]
  · intro l
    fin_cases l <;> simp [a,b,c]
  · intro l m
    fin_cases l <;> fin_cases m <;> simp [p,q,r,d,e,g]


end FormalResearch.Quantum.Renyi.Petz
