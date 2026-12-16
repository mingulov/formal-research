import FormalResearch.Discrete.PackedPivotSupport

/-!
# A certified pair coefficient eliminates a complete Frobenius orbit
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}
  {m n h d w : ℕ} {S : List ℕ}

/-- Coefficients of all positive translation powers vanish in the weighted square. -/
def PivotRelations (c : ℕ → K) :=
  ∀ h d : ℕ, 1≤h → h<80 → 1≤d → d≤16 →
    ∑ i ∈ Icc 1 80, c i*c (pivotMate (h+5*d) i)*
      (pivotCoeff i (pivotMate (h+5*d) i) d : K) = 0

theorem pivot_reduce (r : PivotRelations c) (p : PivotCleared c S)
    (e : pivotCert S m n h d w=true) (a : 1≤h) (b : h<80) (u : 1≤d) (v : d≤16) :
    ∑ i ∈ Icc 1 80, (c i*c (pivotMate (h+5*d) i)*(if i=m then (w:K) else 0) +
      c i*c (pivotMate (h+5*d) i)*(if i=n then (w:K) else 0))=0 := by
  refine Eq.trans ?_ (r h d a b u v)
  apply sum_congr rfl
  intro i hi
  have q := pivot_test e i hi
  rw [beq_iff_eq] at q
  rw [← pivot_guard p,q,← CharP.cast_eq_mod K 3,Nat.cast_add,Nat.cast_ite,
    Nat.cast_ite,Nat.cast_zero,mul_add]

def PivotSide (m n h d w : ℕ) :=
  (m∈Icc 1 80) ∧ (n∈Icc 1 80) ∧ pivotOrbit m n=true ∧
    (1≤h ∧ h<80) ∧ (1≤d ∧ d≤16) ∧ ¬ 3∣w ∧
    pivotMate (h+5*d) m=n ∧ pivotMate (h+5*d) n=m

instance (m n h d w : ℕ) : Decidable (PivotSide m n h d w) := by
  unfold PivotSide;infer_instance

theorem pivot_step (cl : PivotClosed c) (r : PivotRelations c)
    (p : PivotCleared c S) (m n h d w : ℕ)
    (s : PivotSide m n h d w) (e : pivotCert S m n h d w=true) :
    PivotCleared c (m::S) := by
  obtain ⟨a,b,y,⟨q,u⟩,⟨v,t⟩,k,r₁,r₂⟩ := s
  have g := pivot_reduce r p e q u v t
  simp only [sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',if_pos a,if_pos b,r₁,r₂] at g
  rw [mul_comm (c n) (c m),plane_double,neg_eq_zero] at g
  have j : (w:K)≠0 := mt (CharP.cast_eq_zero_iff K 3 w).mp k
  apply pivot_add cl a _ p
  rcases mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_right j) with z|z
  · exact z
  exact (pivot_orbit cl a y).mp z

end FormalResearch.Discrete.Tight.Packed
