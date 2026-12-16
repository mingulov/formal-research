import FormalResearch.Discrete.FanGameCredit

/-!
# Uniformity on the probability simplex
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {s : Law V} {B : V → Prop} {u : ℝ} {w : ℕ → Law V}

def gameMargin (R : (Fin 2 → V) → Prop) (B : V → Prop) (P u δ : ℝ) :=
  ∀ s : Law V, s.mass B ≤ P →
    ∃ f : V → ℝ, GameCredit R B u f ∧
      ∀ y, P-δ ≤ brushCol R s y - f y →
        0 ≤ f y ∧ δ ≤ gameSlice R (fun x => ¬B x) s y

theorem game_compact (w : ℕ → Law V) :
    ∃ s : Law V, ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ Converges (w ∘ r) s := by
  let z (i : ℕ) := (w i).p
  have b (i) : z i ∈ Set.Icc (0 : V → ℝ) 1 := by
    refine ⟨(w i).nn,?_⟩
    intro x
    change (w i).p x ≤ 1
    rw [← Law.mass_single]
    exact (w i).mass_one _
  obtain ⟨x,n,r,u,f⟩ := isCompact_Icc.tendsto_subseq b
  have c := tendsto_pi_nhds.mp f
  have t : ∑ i, x i = 1 := by
    have h := tendsto_finsetSum (a:=x) (f:=fun i j => (w (r j)).p i)
      univ (fun i _ => c i)
    exact tendsto_nhds_unique h (by simp only [Law.total]; exact tendsto_const_nhds)
  exact ⟨⟨x,n.1,t⟩,r,u.tendsto_atTop,c⟩

theorem game_stable (pl : P < 1) (k : P*u ≤ 2*P-1)
    (R : (Fin 2 → V) → Prop) (b : ∀ i, (w i).mass B ≤ P)
    (v : Converges w s) {d : ℕ → ℝ} (l : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ f : V → ℝ, GameCredit R B u f ∧
      ∀ y, P-d i ≤ brushCol R (w i) y - f y →
        0 ≤ f y ∧ d i ≤ gameSlice R (fun x => ¬B x) (w i) y := by
  have a := le_of_tendsto (v.mass B) (Eventually.of_forall b)
  obtain ⟨f,h,t⟩ := game_credit R pl k a
  suffices g : ∀ᶠ i in atTop, ∀ y, P-d i ≤ brushCol R (w i) y - f y →
      0 ≤ f y ∧ d i ≤ gameSlice R (fun x => ¬B x) (w i) y from
    g.mono (fun _ p => ⟨f,h,p⟩)
  apply eventually_all.mpr
  intro y
  rcases t y with j|⟨g,j⟩
  · have c : Tendsto (fun i => brushCol R (w i) y - f y) atTop (𝓝 (brushCol R s y - f y)) :=
      (v.mass (fun x => R (sides x y))).sub tendsto_const_nhds
    have e : Tendsto (fun i => P-d i) atTop (𝓝 P) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=P)).sub l
    exact (c.eventually_lt e j).mono (fun _ p t => False.elim (p.not_ge t))
  have c := v.mass (fun x => ¬B x ∧ R (sides x y))
  exact (l.eventually_lt c j).mono (fun _ p _ => ⟨g,p.le⟩)

theorem game_margin (pl : P < 1) (k : P*u ≤ 2*P-1)
    (R : (Fin 2 → V) → Prop) (B : V → Prop) :
    ∀ᶠ n : ℕ in atTop, gameMargin R B P u (1/((n:ℝ)+1)) := by
  by_contra bad
  obtain ⟨v,h,b⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  unfold gameMargin at b
  have f (i) := not_forall.mp (b i)
  choose w t using f
  have g (i) := Classical.not_imp.mp (t i)
  obtain ⟨s,r,y,c⟩ := game_compact w
  have d := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (h.comp y)
  obtain ⟨i,x⟩ := (game_stable pl k R (fun i => (g (r i)).1) c d).exists
  exact (g (r i)).2 x

end FormalResearch.Discrete.Paths.Fan
