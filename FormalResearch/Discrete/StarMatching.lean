import FormalResearch.Discrete.StarDense

/-!
# Matching witness order for bounded-below density

The converse applies to every admissible simple graph, not just the
particular family of chart constructions.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable {s p₀ : ℝ} {N : ℕ}

theorem dense_necessary (hr : 3 ≤ r) (hs : 0 ≤ s) (hp : 0 < p₀)
    (hl : 2 ≤ l) (hit : DenseHit r l N s p₀) :
    (l:ℝ) ≤ (2+((r:ℝ)+1)*2^r*|log p₀|)*N := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨W,_,_,G,hg,rfl,pe,pl,_,ht⟩ := hit
  rw [Nat.add_sub_cancel] at ht
  have pp := hp.trans_le pe
  have b : cycleD r m G < edgeD r G ^ (r*(m+2)) := by
    rw [← Real.rpow_natCast,Nat.cast_mul]
    exact ht.trans_le (Real.rpow_le_rpow_of_exponent_ge pp pl.le (le_add_of_nonneg_right hs))
  have a := (violation_size hr hg pp b).2
  have t : -log (edgeD r G) ≤ |log p₀| :=
    (neg_le_neg (Real.log_le_log hp pe)).trans (neg_le_abs _)
  have f : 1 ≤ (Fintype.card W:ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card W from Fintype.card_pos)
  have r1 : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have z : ((r+1:ℝ)*2^r-4*r)*Fintype.card W*(-log (edgeD r G)) ≤
      ((r:ℝ)+1)*2^r*Fintype.card W*|log p₀| :=
    mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
      t (neg_nonneg.mpr (Real.log_neg pp pl).le) (by positivity)
  have lo : (m:ℝ) ≤ m*(r:ℝ) := le_mul_of_one_le_right (by positivity) r1
  push_cast
  linarith only [lo,a,z,f]

theorem dense_witness_order (hr : 3 ≤ r) (hs : 0 ≤ s)
    (h : s < (((r-1)/2:ℕ):ℝ)*clockExcess) :
    ∃ p₀ A : ℝ, 0 < p₀ ∧ 0 < A ∧ ∃ K : ℕ, 0 < K ∧
      ∀ l : ℕ, 2 ≤ l →
        DenseHit r l (K*l) s p₀ ∧
        ∀ N : ℕ, DenseHit r l N s p₀ → (l:ℝ) ≤ A*N := by
  obtain ⟨p,pp,K,pk,b⟩ := dense_witness hr hs h
  exact ⟨p,2+((r:ℝ)+1)*2^r*|log p|,pp,by positivity,K,pk,
    fun l hl => ⟨b l hl,fun _ => dense_necessary hr hs pp hl⟩⟩

theorem dense_excess (hs : 0 ≤ s) :
    ∃ R : ℕ, 3 ≤ R ∧ ∀ r : ℕ, R ≤ r →
      ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ K : ℕ, 0 < K ∧
        ∀ l : ℕ, 2 ≤ l → DenseHit r l (K*l) s p₀ := by
  obtain ⟨R,a,b⟩ := threshold s
  exact ⟨R,a,fun r h => dense_witness (a.trans h) hs (b r h)⟩

end FormalResearch.Discrete.Tight.Star
