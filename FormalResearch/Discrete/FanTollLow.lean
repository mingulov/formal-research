import FormalResearch.Discrete.FanTollGap

/-!
# Below one half, even a fixed diagonal needs exponential loss
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

theorem toll_uniform_fixed (g : tollUniform a M P) : tollFixed a M P := by
  obtain ⟨C,f⟩ := g
  intro V _ size p R e
  exact ⟨C,fun d b h w => f d b h w size p R e⟩

theorem toll_one (p : 0 < P) (e : M ≤ 1) : tollUniform a M P := by
  refine ⟨1,?_⟩
  intro d b i j V _ size q R f
  exact spread_atomic (spread_trivial (cluster_shape i j) p f (size.trans e))

theorem toll_diagonal (v : 1 ≤ a) (p : 0 < P) (w : P < 1/2) :
    ∃ q : Fin 2 → Law Bool, Paths.density q dichotomyMatch = P ∧
      ¬ gameFree q dichotomyMatch P a := by
  let β := P^a/2
  have b : 0 < β := by unfold β; positivity
  have s : β ≤ P/2 := by
    have t := pow_le_pow_of_le_one p.le (by linarith : P ≤ 1) v
    rw [pow_one] at t
    exact div_le_div_of_nonneg_right t (by norm_num)
  obtain ⟨L,l,u,e,g⟩ := dichotomy_degrees p w.le b.le s
  have r : L < P := (div_lt_one p).mp (g.trans_lt
    (sub_lt_self _ (div_pos (mul_pos b (by linarith only [w])) p)))
  let q := sides (coin (1-L) (sub_nonneg.mpr u) (by linarith))
    (coin β b.le (by linarith))
  refine ⟨q,?_,?_⟩
  · rw [← (brush_means q dichotomyMatch).2]
    norm_num [q,Law.av,brushCol,brushMark,dichotomyMatch,sides,coin]
    linarith only [e]
  rintro ⟨x,y,c,_,_,h,t⟩
  have xy : x = y := c
  subst y
  cases x
  · norm_num [q,Law.av,brushCol,brushMark,dichotomyMatch,sides,coin] at t
    linarith only [t,r]
  norm_num [q,Law.av,brushRow,brushMark,dichotomyMatch,sides,coin] at h
  unfold β at h
  linarith only [h,pow_pos p a]

theorem toll_low (v : 1 ≤ a) (p : 0 < P) (w : P < 1/2) :
    (tollFixed a M P ↔ M ≤ 1) ∧ (tollUniform a M P ↔ M ≤ 1) := by
  have k (g : tollFixed a M P) : M ≤ 1 := by
    by_contra! q
    obtain ⟨z,e,f⟩ := toll_diagonal v p w
    have h := (game_instance_iff (m:=a-1) p e).mp (g (by simp;omega) z _ e)
    rw [Nat.sub_add_cancel v] at h
    exact f h
  exact ⟨⟨k,fun e => toll_uniform_fixed (toll_one p e)⟩,
    ⟨fun g => k (toll_uniform_fixed g),toll_one p⟩⟩

end FormalResearch.Discrete.Paths.Fan
