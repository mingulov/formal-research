import FormalResearch.Discrete.FanOptimal

/-!
# Sharp asymptotic on K_(s,d)

The infimum uses the same law for every pin in each instance.
The earlier width may vary, and need not be bounded.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


theorem biclique_window {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ s d : ℕ, 1 ≤ s → N ≤ d → (s:ℝ) ≤ δ*log d →
      1-ε ≤ optimal (biclique s d) * log d / d ∧
      optimal (biclique s d) * log d / d ≤ 1+ε := by
  obtain ⟨δ,p,N,n,b⟩ := rectangle_leading he
  refine ⟨δ,p,N,n,?_⟩
  intro s d hs hd thin
  have dl : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have pl := log_pos dl
  have dp : 0 < (d:ℝ) := by positivity
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs (show 2 ≤ d by omega)
  obtain ⟨z,_,up⟩ := b r (by omega) (by rwa [u,j])
  have g : optimal (biclique s d) ≤ (1+ε)*J.card/log J.card := optimal_le up
  rw [j,le_div_iff₀ pl] at g
  rw [j,div_le_iff₀ pl] at z
  exact ⟨(le_div_iff₀ dp).mpr z,(div_le_iff₀ dp).mpr g⟩

theorem biclique_growth (s : ℕ → ℕ) (hs : ∀ᶠ n in atTop, 1 ≤ s n)
    (thin : Tendsto (fun n => (s n:ℝ) / log n) atTop (𝓝 0)) :
    Tendsto (fun n => optimal (biclique (s n) n) * log n / n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,p,N,n,b⟩ := biclique_window (show 0 < ε/2 by positivity)
  filter_upwards [eventually_ge_atTop N,hs,thin.eventually (gt_mem_nhds p)] with d hd h u
  have dl : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have z : (s d:ℝ) ≤ δ*log d := (div_le_iff₀ (log_pos dl)).mp u.le
  obtain ⟨lo,hi⟩ := b _ d h hd z
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem fixed_biclique {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n => optimal (biclique s n) * log n / n) atTop (𝓝 1) := by
  apply biclique_growth (fun _ => s) (Eventually.of_forall (fun _ => hs))
  have a : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := a.inv_tendsto_atTop.const_mul (s:ℝ)
  rw [mul_zero] at h
  simp only [div_eq_mul_inv]
  exact h

end FormalResearch.Discrete.Paths.Fan
