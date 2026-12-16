import FormalResearch.Discrete.FanPhaseSufficient

/-!
# No growth condition at densities strictly above one half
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

theorem phase_high_width (hp : 0 < P) (e : Paths.density p R = P) (nb : 1 ≤ b)
    (l : η ≤ 1/8) (z : η < 2*P-1)
    (v : (p 1).mass (clusterZone p R P b)+P ≤ 1+η) :
    (b:ℝ) ≤ (P*(1/8))/(2*P-1-η) := by
  let Z := clusterZone p R P b
  have g : P/(16*b) ≤ (p 0).mass (clusterRich p R Z P b) :=
    cluster_supply nb hp e (by linarith only [v,l])
  obtain ⟨y,hy⟩ : ∃ y, clusterRich p R Z P b y := by
    by_contra! h
    rw [Law.mass_empty _ h] at g
    exact (show 0 < P/(16*b) by positivity).not_ge g
  have a : P*(1-1/8/(b:ℝ)) ≤ (p 1).mass Z := hy.trans (cluster_degree p R Z y).2.1
  have w : 2*P-1-η ≤ P*(1/8)/(b:ℝ) := by
    rw [mul_div_assoc]
    change (p 1).mass Z + P ≤ _ at v
    linarith only [v,a]
  rw [le_div_iff₀ (sub_pos.mpr z),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp w

/-- Above one half even the larger width is unrestricted; no cap is needed. -/
theorem phase_high (hd : 2 ≤ d) (hp : 1/2 < P) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → J.card = d → AtDensity A P C := by
  let η := min (1/8) ((2*P-1)/2)
  have n : 0 < η := lt_min (by norm_num) (by linarith)
  have l : η ≤ 1/8 := min_le_left _ _
  have z : η < 2*P-1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let k := ⌈P*(1/8)/(2*P-1-η)⌉₊
  refine ⟨max (clusterLargePrice d η) ((4*budgetLoss (d+1) k)^(d+1)),?_⟩
  intro I E _ _ A U W J i j r len V _ p R e
  subst d
  have a : 0 < P := by linarith
  rcases le_total (1+η) ((p 1).mass (clusterZone p R P W.card)+P) with h|h
  · exact enlarge (cluster_large r hd a e n l h) (le_max_left _ _)
  have b := phase_high_width a e (card_pos.mpr ⟨i,(cluster_shared r).2⟩) l z h
  have u : (W.card:ℝ) ≤ (k:ℝ) := b.trans (Nat.le_ceil _)
  exact enlarge (phase_region r (show W.card ≤ k by exact_mod_cast u)
    (e.symm ▸ a)) (le_max_right _ _)

end FormalResearch.Discrete.Paths.Fan
