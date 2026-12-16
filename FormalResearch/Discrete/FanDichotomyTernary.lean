import FormalResearch.Discrete.FanDichotomyCapped

/-!
# Strict width threshold for any bounded alphabet sequence from three up
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n gD N : ι → ℕ} {x : ℝ}

/-- Already three letters force the strict width condition, irrespective
of how many nonempty copies there are at each index. -/
theorem dichotomy_required (hd : ∀ k, 1 ≤ gD k) (s : ∀ k, m k ≤ n k) (u : ∀ k, 3 ≤ N k)
    (v : ∀ k, FiniteAll (clusterPattern (gD k) (m k) (n k)) (N k) C) :
    ∃ x K : ℝ, 1 < x ∧ x < 2 ∧ 1 ≤ K ∧ ∀ k, (n k:ℝ)+1 ≤ K*x^(m k+1) := by
  obtain ⟨δ,Q,h,l,z,q,t,w⟩ := dichotomy_window (max 1 C)
  have a : 0 < Q := by linarith
  let K := 4*max 1 C/(δ*Q/2*(δ/2))
  refine ⟨1/Q,max 1 K,(lt_div_iff₀ a).mpr (by linarith),
    (div_lt_iff₀ a).mpr (by linarith),le_max_left _ _,?_⟩
  intro k
  have g := dichotomy_cost (cluster_shape (hd k) (s k)) a t.le (le_max_left _ _) h l z
    (w Q q.le le_rfl) (phase_weaken (v k a) (u k) (le_max_right _ _))
  obtain ⟨_,i,j⟩ := cluster_sizes (gD k) (m k) (n k)
  rw [i,j] at g
  push_cast at g
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact g.trans (le_max_right _ _)

/-- Uniform upper bound for any bounded alphabet sequence. -/
theorem dichotomy_uniform {M : ℕ} (hd : 2 ≤ d) (nx : 1 < x) (xl : x < 2)
    (kc : 1 ≤ K) (s : ∀ k, m k ≤ n k) (u : ∀ k, N k ≤ M)
    (v : ∀ k, (n k:ℝ)+1 ≤ K*x^(m k+1)) :
    ∃ C : ℝ, ∀ k, FiniteAll (clusterPattern d (m k) (n k)) (N k) C := by
  let Q := 1/x
  have q : 1/2 < Q := (lt_div_iff₀ (zero_lt_one.trans nx)).mpr (by linarith)
  let η := min (1/8) ((2*Q-1)/2)
  have y : 0 < η := lt_min (by norm_num) (by linarith)
  have l : η ≤ 1/8 := min_le_left _ _
  have z : η < 2*Q-1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let B := max (K*x) ((1/8)/(2*Q-1-η))
  refine ⟨max (clusterLargePrice d η) (dichotomyBill d M B),?_⟩
  intro k P hp V _ size p R e
  obtain ⟨len,i,j⟩ := cluster_sizes d (m k) (n k)
  have r := cluster_shape (by omega : 1 ≤ d) (s k)
  have length : 2 ≤ (clusterJ d (m k) (n k)).card := by omega
  rcases le_total (1+η) ((p 1).mass (clusterZone p R P (clusterW d (m k) (n k)).card)+P)
    with a|a
  · have out := cluster_large r length hp e y l a
    rw [len] at out
    exact enlarge out (le_max_left _ _)
  have t : ((clusterW d (m k) (n k)).card:ℝ)*P^((clusterU d (m k) (n k)).card-1) ≤ B := by
    rcases le_total P Q with g|g
    · rw [i,j]
      exact (dichotomy_short (by omega) hp nx g kc (by push_cast; exact v k)).trans
        (le_max_left _ _)
    have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
    have b := phase_high_width hp e (b:=(clusterW d (m k) (n k)).card) (by omega) l (by linarith only [z,g]) a
    refine le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ hp.le pl)) (b.trans (le_trans ?_ (le_max_right _ _)))
    exact div_le_div₀ (by norm_num) (by linarith only [pl])
      (sub_pos.mpr z) (by linarith only [g])
  have out := dichotomy_capped r length hp t M (size.trans (u k)) p R e
  rw [len] at out
  exact enlarge out (le_max_right _ _)

end FormalResearch.Discrete.Paths.Fan
