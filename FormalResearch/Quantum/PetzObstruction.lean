import FormalResearch.Quantum.PetzDimension

/-!
# A sharp dimension obstruction at the erasure endpoint

If both prescribed marginal entropies are interior, each fair input
needs dimension at least two. To meet the lower bound one needs three.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {C : Sq ι}

theorem common_only (h : OrthogonalStates A B C) (hm : 1 < m)
    (t : (A+C+(B+C)).trace = 1) (c : C.trace = 1/2) :
    up m (cq (A+C) (B+C)) = log 2 := by
  have n : (1:ℝ) < m := by exact_mod_cast hm
  have e : C.trace.re = 1/2 := by rw [c]; norm_num
  rw [up,cost_erasure h (by omega) t,e,show (1:ℝ)+(2^m-2)*(1/2)=2^m/2 by ring,
    Real.log_div (by positivity) (by norm_num),Real.log_pow]
  rw [div_eq_iff (by linarith : (m:ℝ)-1 ≠ 0)]
  ring

theorem interior_erasure_dim (s : FairBit P Q) (hm : 1 < m)
    (l : 0 < up m (cq P Q)) (r : up m (cq P Q) < log 2)
    (e : ErasureExperiment P Q) : 3 ≤ Fintype.card ι := by
  obtain ⟨A,B,C,h,rfl,rfl⟩ := e
  apply three_sectors h
  · intro a
    have t := s.2.1
    rw [a,zero_add] at t
    exact (ne_of_lt r) (common_only h hm s.1.norm t)
  · intro b
    have t := s.2.2
    rw [b,zero_add] at t
    exact (ne_of_lt r) (common_only h hm s.1.norm t)
  · intro c
    rw [up,cost_erasure h (by omega) s.1.norm,c,trace_zero,Complex.zero_re,
      mul_zero,add_zero,Real.log_one,zero_div] at l
    exact (lt_irrefl _ l)

omit [DecidableEq ι] in
theorem equal_small (s : FairBit P Q) (e : Fintype.card ι ≤ 1) : P = Q := by
  have h := Fintype.card_le_one_iff_subsingleton.mp e
  ext i j
  have f : ∀ X : Sq ι, X.trace = X i j := by
    intro X
    unfold Matrix.trace
    rw [Finset.sum_eq_single i]
    · rw [diag_apply,Subsingleton.elim j i]
    · exact fun b _ g => (g (Subsingleton.elim b i)).elim
    · simp
  exact (f P).symm.trans (s.2.1.trans (s.2.2.symm.trans (f Q)))

theorem fair_dim (s : FairBit P Q) (hm : 1 < m)
    (r : up m (cq P Q) < log 2) : 2 ≤ Fintype.card ι := by
  by_contra! e
  obtain rfl := equal_small s (by omega)
  have h : OrthogonalStates (0 : Sq ι) 0 P :=
    ⟨PosSemidef.zero,PosSemidef.zero,s.1.left,by simp,by simp,by simp⟩
  have k := common_only h hm (by simpa using s.1.norm) s.2.1
  simp only [zero_add] at k
  exact ne_of_lt r k

theorem hgt_V_17_minimum_dimension (s : FairBit P Q) (t : FairBit R S)
    (lo : 4 ≤ m) (hi : m ≤ 7)
    (l : 0 < up m (cq P Q)) (r : up m (cq P Q) < log 2)
    (g : 0 < up m (cq R S)) (f : up m (cq R S) < log 2)
    (e : up m (cnot P Q R S) = floorH m (up m (cq P Q)) (up m (cq R S))) :
    2 ≤ Fintype.card ι ∧ 2 ≤ Fintype.card κ ∧ (3 ≤ Fintype.card ι ∨ 3 ≤ Fintype.card κ) := by
  have n : 1 < m := by omega
  exact ⟨fair_dim s n r,fair_dim t n f,((hgt_V_17_bec_iff s.1 t.1 lo hi).mp e).imp
    (interior_erasure_dim s n l r) (interior_erasure_dim t n g f)⟩


end FormalResearch.Quantum.Renyi.Petz
