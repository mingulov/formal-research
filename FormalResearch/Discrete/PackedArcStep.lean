import FormalResearch.Discrete.PackedArcSupport

/-!
# A single coefficient certificate kills all six conjugates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}
  {m n h d w : ℕ} {S : ℕ}

/-- Coefficients of all positive translation powers vanish in the weighted square. -/
def ArcRelations (c : ℕ → K) :=
  ∀ h d : ℕ, 1≤h → h≤728 → 1≤d → d≤728 → 728≤h+d → h+d<1456 →
    ∑ i ∈ Icc 1 728, c i*c (arcMate (h+d) i)*
      (arcCoeff i (arcMate (h+d) i) h d : K) = 0

theorem arc_reduce (r : ArcRelations c) (p : ArcCleared c S)
    (e : arcCert S m n h d w=true) (a : 1≤h) (b : h≤728) (u : 1≤d) (v : d≤728) (t : 728≤h+d) (y : h+d<1456) :
    ∑ i ∈ Icc 1 728, (c i*c (arcMate (h+d) i)*(if i=m then (w:K) else 0) +
      c i*c (arcMate (h+d) i)*(if i=n then (w:K) else 0))=0 := by
  refine Eq.trans ?_ (r h d a b u v t y)
  apply sum_congr rfl
  intro i hi
  have q := pivot_test e i hi
  rw [beq_iff_eq] at q
  rw [← arc_guard p,q,← CharP.cast_eq_mod K 3,Nat.cast_add,Nat.cast_ite,
    Nat.cast_ite,Nat.cast_zero,mul_add]

def ArcSide (m n h d w : ℕ) :=
  (m∈Icc 1 728) ∧ (n∈Icc 1 728) ∧ (arcOrbit m).testBit n=true ∧
    (1≤h ∧ h≤728) ∧ (1≤d ∧ d≤728) ∧ 728≤h+d ∧ h+d<1456 ∧ ¬ 3∣w ∧
    arcMate (h+d) m=n ∧ arcMate (h+d) n=m

instance (m n h d w : ℕ) : Decidable (ArcSide m n h d w) := by
  unfold ArcSide;infer_instance

theorem arc_step (cl : ArcClosed c) (r : ArcRelations c)
    (p : ArcCleared c S) (m n h d w : ℕ)
    (s : ArcSide m n h d w) (e : arcCert S m n h d w=true) :
    ArcCleared c (S ||| arcOrbit m) := by
  obtain ⟨a,b,y,⟨q,u⟩,⟨v,t⟩,g₁,g₂,k,r₁,r₂⟩ := s
  have g := arc_reduce r p e q u v t g₁ g₂
  simp only [sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',if_pos a,if_pos b,r₁,r₂] at g
  rw [mul_comm (c n) (c m),plane_double,neg_eq_zero] at g
  have j : (w:K)≠0 := mt (CharP.cast_eq_zero_iff K 3 w).mp k
  apply arc_add cl a _ p
  rcases mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_right j) with z|z
  · exact z
  exact (arc_orbit cl a y).mp z

end FormalResearch.Discrete.Tight.Packed
