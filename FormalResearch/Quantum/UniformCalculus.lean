import FormalResearch.Quantum.Averaging
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform calculus under a positive mean

Only compact uniform continuity and the real mean value theorem are used.
In particular no measurability assumptions on a choice of spectral frames
are needed for differentiation.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set Filter
open scoped Topology

variable {a : ℝ} {l r t : ℝ} {f g : ℝ → ℝ → ℝ}

theorem Avg.continuousOn {X : Type} [MetricSpace X] {s : Set X} (m : Avg a)
    {F : X → ℝ → ℝ} (hs : IsCompact s)
    (hc : ContinuousOn (fun p : X × ℝ => F p.1 p.2) (s ×ˢ Icc a 1)) :
    ContinuousOn (fun x => m.L (F x)) s := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  obtain ⟨δ,hδ,d⟩ := Metric.uniformContinuousOn_iff.mp
    ((hs.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun x hx dxy => ?_⟩
  rw [Real.dist_eq,← map_sub]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply m.abs_le
  intro u hu
  have v := d (x,u) ⟨hx,hu⟩ (y,u) ⟨hy,hu⟩ (by
    simp only [Prod.dist_eq,dist_self]
    exact max_lt dxy hδ)
  rw [Real.dist_eq] at v
  exact v.le

private theorem between_slope (hd : ∀ s ∈ Icc l r, HasDerivAt (fun v => f v t) (g s t) s)
    {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : x < y) :
    ∃ z ∈ Ioo x y, slope (fun v => f v t) x y = g z t := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (fun v => f v t) (fun v => g v t) hxy
    (fun s hs => (hd s ⟨hx.1.trans hs.1,hs.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    (fun s hs => hd s ⟨hx.1.trans hs.1.le,hs.2.le.trans hy.2⟩)
  exact ⟨z,hz,(slope_def_field _ _ _).trans h.symm⟩

theorem Avg.hasDerivAt (m : Avg a)
    (hd : ∀ s ∈ Icc l r, ∀ u ∈ Icc a 1, HasDerivAt (fun v => f v u) (g s u) s)
    (hc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc l r ×ˢ Icc a 1))
    (ht : t ∈ Ioo l r) :
    HasDerivAt (fun s => m.L (f s)) (m.L (g t)) t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,d⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc)
    (ε/2) (half_pos hε)
  have ht' : t ∈ Icc l r := ⟨ht.1.le,ht.2.le⟩
  have n : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo l r :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have b : ∀ᶠ s in 𝓝[≠] t, dist s t < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)
  filter_upwards [n,b,self_mem_nhdsWithin] with s hs hst ne
  have hs' : s ∈ Icc l r := ⟨hs.1.le,hs.2.le⟩
  have sne : s ≠ t := ne
  have e : slope (fun s => m.L (f s)) t s - m.L (g t) =
      m.L ((s-t)⁻¹ • (f s - f t) - g t) := by
    rw [slope_def_module,map_sub,map_smul,map_sub]
  rw [Real.dist_eq,e]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply m.abs_le
  intro u hu
  have zd (z : ℝ) (hz : z ∈ Icc l r) (dz : dist z t < δ) :
      |g z u - g t u| ≤ ε/2 := by
    have v := d (z,u) ⟨hz,hu⟩ (t,u) ⟨ht',hu⟩ (by
      simp only [Prod.dist_eq,dist_self]
      exact max_lt dz hδ)
    rw [Real.dist_eq] at v
    exact v.le
  change |(s-t)⁻¹ • (f s u - f t u) - g t u| ≤ ε/2
  rw [← slope_def_module (fun v => f v u) t s]
  rw [Real.dist_eq,abs_lt] at hst
  rcases lt_or_gt_of_ne sne with lt|lt
  · obtain ⟨z,hz,eq⟩ := between_slope (f:=f) (g:=g) (t:=u)
      (fun v hv => hd v hv u hu) hs' ht' lt
    rw [slope_comm,eq]
    apply zd z ⟨hs.1.le.trans hz.1.le,hz.2.le.trans ht.2.le⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2,hst.1,hst.2]
  · obtain ⟨z,hz,eq⟩ := between_slope (f:=f) (g:=g) (t:=u)
      (fun v hv => hd v hv u hu) ht' hs' lt
    rw [eq]
    apply zd z ⟨ht.1.le.trans hz.1.le,hz.2.le.trans hs.2.le⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2,hst.1,hst.2]

end FormalResearch.Quantum.Erasure
