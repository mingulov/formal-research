import FormalResearch.Discrete.FanApertureWindow

/-!
# A compact-window equivalence with a movable breakpoint
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {η : ℝ}

theorem aperture_window_sufficient (d : ℕ) (n : 0 < η) (q : 1/2 < Q) (kc : 1 ≤ K) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I) (N : ℕ) (P : ℝ),
      ClusterRows A U W J i j → J.card = d → η ≤ P → P ≤ 1-η →
        apertureWindow P Q U.card W.card N ≤ K → SpreadAt A N P C := by
  obtain ⟨k,b⟩ := exists_nat_gt (2/(Q-1/2))
  have g : (0:ℝ) < k := (div_pos (by norm_num) (sub_pos.mpr q)).trans b
  have v : 1 ≤ k := Nat.cast_pos.mp g
  have f : 2/(k:ℝ) ≤ Q-1/2 := by
    rw [div_le_iff₀ g]
    linarith only [(div_lt_iff₀ (sub_pos.mpr q)).mp b]
  let B := exp (3+((d:ℝ)+1)*(9*K/η))
  let D := exp (2+1/(Q-1/2)+((d:ℝ)*(9*k*K/η)+9*k*(K/η)/η))
  refine ⟨max B D,?_⟩
  intro I E _ _ A U W J i j N P s len l u h V _ size p R e
  have hp := n.trans_le l
  have pl : P < 1 := by linarith
  have kp := zero_lt_one.trans_le kc
  rcases le_or_gt P Q with a|a
  · have x : (W.card:ℝ)*N*P^U.card ≤ K := by
      simpa only [apertureWindow,apertureWidth,if_pos a] using h
    refine spread_enlarge (aperture_low s len hp e size kc x) (le_trans ?_ (le_max_left _ _))
    unfold B
    gcongr
  have x : (U.card:ℝ)*N*P^U.card ≤ K := by
    simpa only [apertureWindow,apertureWidth,if_neg a.not_ge] using h
  have w : 2/(k:ℝ) ≤ P-1/2 := f.trans (by linarith)
  refine spread_enlarge (aperture_high s len (q.trans a) pl e size kc v w x)
    (le_trans ?_ (le_max_right _ _))
  have t : η ≤ 1-P := by linarith
  have q' := sub_pos.mpr q
  unfold apertureHighPrice D
  gcongr

variable {ι : Type} {m n N : ι → ℕ} {D : ι → ℝ}

/-- The long width must stay affordable not just through 1/2, but a
uniform positive distance beyond it. Densities and caps may oscillate. -/
theorem aperture_window_iff (hd : 1 ≤ d) (en : 0 < η)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k)
    (low : ∀ k, η ≤ D k) (high : ∀ k, D k ≤ 1-η) :
    (∃ C : ℝ, ∀ k, SpreadAt (clusterPattern d (m k) (n k)) (N k) (D k) C) ↔
      ∃ Q K : ℝ, 1/2 < Q ∧ 1 ≤ K ∧
        ∀ k, apertureWindow (D k) Q (m k+1) (n k+1) (N k) ≤ K := by
  constructor
  · rintro ⟨C,f⟩
    obtain ⟨Q,K,q,c,h⟩ := aperture_window_required en (le_max_left 1 C)
    refine ⟨Q,K,q,c,?_⟩
    intro k
    have b := h _ _ _ _ _ _ _ _ (cluster_shape hd (s k)) (l k) (low k) (high k)
      (fun size p R e => spread_enlarge (f k size p R e) (le_max_right _ _))
    obtain ⟨_,u,w⟩ := cluster_sizes d (m k) (n k)
    rwa [u,w] at b
  rintro ⟨Q,K,q,c,h⟩
  obtain ⟨C,g⟩ := aperture_window_sufficient d en q c
  refine ⟨C,?_⟩
  intro k
  obtain ⟨len,u,w⟩ := cluster_sizes d (m k) (n k)
  exact g _ _ _ _ _ _ _ _ (cluster_shape hd (s k)) len (low k) (high k)
    (by rw [u,w]; exact h k)

end FormalResearch.Discrete.Paths.Fan
