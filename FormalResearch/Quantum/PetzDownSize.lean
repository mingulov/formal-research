import FormalResearch.Quantum.PetzDownBoundary

/-!
# Sharp side dimensions for the sandwiched region

At the erasure endpoint an interior fair experiment still needs two
side dimensions each and three on at least one side. This proof does
not implicitly assume that the tilt preserves fair priors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem down_fair_dim (s : FairBit P Q) (hm : 1 < m)
    (r : entropy m (cq P Q) < log 2) : 2 ≤ Fintype.card ι := by
  by_contra! h
  obtain rfl := equal_small s (by omega)
  exact (ne_of_lt r) (down_identical s.1 hm)

theorem down_erasure_dim (s : FairBit P Q) (hm : 1 < m)
    (l : 0 < entropy m (cq P Q)) (r : entropy m (cq P Q) < log 2)
    (h : ErasureExperiment P Q) : 3 ≤ Fintype.card ι := by
  obtain ⟨A,B,C,u,rfl,rfl⟩ := h
  have t := s.2.1.trans s.2.2.symm
  rw [trace_add,trace_add,add_left_inj] at t
  have e : A ≠ B := by
    rintro rfl
    exact (ne_of_lt r) (down_identical s.1 hm)
  apply three_sectors u
  · intro a
    have q := u.2.1.trace_eq_zero_iff.mp (t.symm.trans (by rw [a,trace_zero]))
    exact e (a.trans q.symm)
  · intro b
    have p := u.1.trace_eq_zero_iff.mp (t.trans (by rw [b,trace_zero]))
    exact e (p.trans b.symm)
  · intro c
    have z := down_orthogonal s.1 (by rw [c,add_zero,add_zero]; exact u.2.2.2.1) (by omega : 0 < m)
    exact (ne_of_gt l) z

theorem down_product_bound (s : FairBit P Q) (t : FairBit R S)
    (lo : 4 ≤ m) (hi : m ≤ 7)
    (l : 0 < entropy m (cq P Q)) (r : entropy m (cq P Q) < log 2)
    (g : 0 < entropy m (cq R S)) (f : entropy m (cq R S) < log 2)
    (e : output m P Q R S = bec m (scalar m (cq P Q)) (scalar m (cq R S))) :
    2 ≤ Fintype.card ι ∧ 2 ≤ Fintype.card κ ∧
    (3 ≤ Fintype.card ι ∨ 3 ≤ Fintype.card κ) ∧ 6 ≤ Fintype.card ι * Fintype.card κ := by
  have a := down_fair_dim s (by omega : 1 < m) r
  have b := down_fair_dim t (by omega : 1 < m) f
  refine ⟨a,b,?_⟩
  rcases (erasure_transfer s.1 t.1 lo hi).2.mp e with h|h
  · have c := down_erasure_dim s (by omega) l r h
    exact ⟨Or.inl c,Nat.mul_le_mul c b⟩
  · have c := down_erasure_dim t (by omega) g f h
    exact ⟨Or.inr c,Nat.mul_le_mul a c⟩

end FormalResearch.Quantum.Renyi.Petz
