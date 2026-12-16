import FormalResearch.Discrete.FanApertureCeiling

/-!
# Testing all positive densities below a fixed ceiling requires two probes
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n N : ι → ℕ}

theorem aperture_band_iff (hd : 1 ≤ d) (dp : 0 < D) (dl : D < 1)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k) :
    (∃ C : ℝ, ∀ k, apertureBand (clusterPattern d (m k) (n k)) (N k) D C) ↔
      ∃ Q K : ℝ, 1/2 < Q ∧ 1 ≤ K ∧ ∀ k,
        ((m k:ℝ)+1)*N k*D^(m k+1) ≤ K ∧
        ((n k:ℝ)+1)*N k*(min D Q)^(m k+1) ≤ K := by
  constructor
  · rintro ⟨C,f⟩
    obtain ⟨g,z,w,v⟩ := aperture_margin dp dl
    obtain ⟨Q,K,q,c,h⟩ := aperture_window_required g (le_max_left 1 C)
    have b (k) (P : ℝ) (low : apertureMargin D ≤ P) (high : P ≤ D) :
        apertureWindow P Q (m k+1) (n k+1) (N k) ≤ K := by
      have a := h _ _ _ _ _ _ _ _ (cluster_shape hd (s k)) (l k) low (high.trans v)
        (fun size p R e =>
          spread_enlarge (f k (g.trans_le low) high size p R e) (le_max_right _ _))
      obtain ⟨_,u,x⟩ := cluster_sizes d (m k) (n k)
      rwa [u,x] at a
    refine ⟨Q,K,q,c,?_⟩
    intro k
    constructor
    · have a := b k D z le_rfl
      have t : m k+1 ≤ apertureWidth D Q (m k+1) (n k+1) := by
        unfold apertureWidth
        split
        · exact Nat.succ_le_succ (s k)
        exact le_rfl
      have u : (m k:ℝ)+1 ≤ apertureWidth D Q (m k+1) (n k+1) := by exact_mod_cast t
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u
        (Nat.cast_nonneg _)) (pow_nonneg dp.le _)) a
    have a := b k (min D Q) (le_min z (w.trans q.le)) (min_le_left _ _)
    rwa [apertureWindow,apertureWidth,if_pos (min_le_right _ _),Nat.cast_add,Nat.cast_one] at a
  rintro ⟨Q,K,q,c,h⟩
  obtain ⟨C,t⟩ := aperture_band_upper d dp dl q c
  refine ⟨C,?_⟩
  intro k
  obtain ⟨len,u,w⟩ := cluster_sizes d (m k) (n k)
  exact t _ _ _ _ _ _ _ (cluster_shape hd (s k)) len
    (by rw [u,Nat.cast_add,Nat.cast_one]; exact (h k).1)
    (by rw [u,w,Nat.cast_add,Nat.cast_one]; exact (h k).2)

/-- One probe suffices if the ceiling is at or below one half. -/
theorem aperture_band_half (hd : 1 ≤ d) (dp : 0 < D) (dl : D ≤ 1/2)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k) :
    (∃ C : ℝ, ∀ k, apertureBand (clusterPattern d (m k) (n k)) (N k) D C) ↔
      ∃ C : ℝ, ∀ k, SpreadAt (clusterPattern d (m k) (n k)) (N k) D C := by
  constructor
  · rintro ⟨C,f⟩
    exact ⟨C,fun k => f k dp le_rfl⟩
  intro g
  obtain ⟨K,c,h⟩ := (aperture_iff hd dp (by linarith : D < 1) s l).mp g
  refine ⟨exp (3+((d:ℝ)+1)*(9*K/D)),?_⟩
  intro k P hp pl
  obtain ⟨len,u,w⟩ := cluster_sizes d (m k) (n k)
  refine aperture_band_low (cluster_shape hd (s k)) len hp pl c ?_
  rw [u,w]
  simpa only [apertureScore,apertureWidth,if_pos dl] using h k

end FormalResearch.Discrete.Paths.Fan
