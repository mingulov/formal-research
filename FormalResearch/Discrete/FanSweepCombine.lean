import FormalResearch.Discrete.FanSweepSmall

/-!
# Every moving budget, without regularity assumptions

Extract the degree scale along a bad subsequence. It either
diverges or has a finite accumulation point.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_extract (y : ℕ → ℝ) (hy : ∀ᶠ i in atTop, 0 ≤ y i)
    (w : ¬ Tendsto y atTop atTop) :
    ∃ x : ℝ, ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ Tendsto (y ∘ r) atTop (𝓝 x) := by
  rw [tendsto_atTop] at w
  obtain ⟨m,t⟩ := not_forall.mp w
  have g : ∃ᶠ i in atTop, y i ∈ Set.Icc 0 m :=
    (hy.and_frequently (not_eventually.mp t)).mono fun _ p => ⟨p.1,(lt_of_not_ge p.2).le⟩
  obtain ⟨x,_,r,p,f⟩ := isCompact_Icc.tendsto_subseq' g
  exact ⟨x,r,p.tendsto_atTop,f⟩

theorem sweep_normalized
    (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 0 < E i) :
    Tendsto (fun i => sweepRatio (V i) (D i) (K i) (E i)) atTop (𝓝 1) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  let y (i : ℕ) := sweepScale (Fintype.card (V (s i))) (E (s i))
  by_cases h : Tendsto y atTop atTop
  · exact ⟨id,sweep_large (V:=fun i => V (s i)) (D:=D ∘ s) (K:=K ∘ s) (E:=E ∘ s)
      (l.comp hs) (hs.eventually t) h⟩
  have a : ∀ᶠ i in atTop, 0 ≤ y i := by
    filter_upwards [hs.eventually t,hs.eventually (l.eventually_ge_atTop 2)] with i u v
    exact mul_nonneg (sq_nonneg _) (sweep_pos v u.2.2.2).1.le
  obtain ⟨x,r,g,u⟩ := sweep_extract y a h
  have w := hs.comp g
  refine ⟨r,?_⟩
  rcases le_or_gt x 1 with b|b
  · exact sweep_small (V:=fun i => V (s (r i))) (D:=D ∘ s ∘ r) (K:=K ∘ s ∘ r) (E:=E ∘ s ∘ r)
      (l.comp w) (w.eventually t) b u
  exact sweep_middle (V:=fun i => V (s (r i))) (D:=D ∘ s ∘ r) (K:=K ∘ s ∘ r) (E:=E ∘ s ∘ r)
    (l.comp w) (w.eventually t) b u

end FormalResearch.Discrete.Paths.Fan
