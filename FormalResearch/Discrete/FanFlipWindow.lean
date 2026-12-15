import FormalResearch.Discrete.FanMarginDichotomy

/-!
# The unit-cap window below the margin threshold

Choose a low degree with room on both sides of the target density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}


def FlipWindow (d : ℕ) (P q : ℝ) :=
  0 < q ∧ q < 1 ∧ P < q^(d-1) ∧ q^(d-1)*(1-P*q) < 1-P

theorem flip_window (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed d P) :
    ∃ q : ℚ, FlipWindow d P q := by
  obtain ⟨x,n,l,_,r,e,v⟩ := room_exists hd hp pl f
  have y : P*(1-P*x) < 1-P := by
    have a := (share_factors hp pl l.le).1
    linarith only [mul_lt_mul_of_pos_right r a,e]
  have z : x^(d-1)*(1-P*x) < 1-P := by
    apply lt_of_mul_lt_mul_left _ n.le
    rw [← mul_assoc,mul_comm x (x^(d-1)),← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_lt_mul_of_pos_right v (share_factors hp pl l.le).1,e]
  have seed : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P ≤ t^(d-1) ∧ t^(d-1)*(1-P*t) < 1-P := by
    rcases le_total P (x^(d-1)) with g|g
    · exact ⟨x,n,l,g,z⟩
    obtain ⟨t,⟨a,b⟩,h⟩ := intermediate_value_Icc l.le
      (show ContinuousOn (fun t : ℝ => t^(d-1)) (Set.Icc x 1) by fun_prop)
      (show P ∈ Set.Icc (x^(d-1)) ((1:ℝ)^(d-1)) from ⟨g,by simpa using pl.le⟩)
    change t^(d-1) = P at h
    refine ⟨t,n.trans_le a,b.lt_of_ne ?_,h.ge,?_⟩
    · rintro rfl; rw [one_pow] at h; exact pl.ne' h
    rw [h]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left a hp.le) _) hp.le) y
  obtain ⟨t,a,b,g,h⟩ := seed
  have c : Continuous (fun t : ℝ => t^(d-1)*(1-P*t)) := by fun_prop
  have m : ∀ᶠ u : ℝ in 𝓝 t, u^(d-1)*(1-P*u) < 1-P :=
    c.continuousAt.eventually_lt continuousAt_const h
  obtain ⟨ε,k,o⟩ := Metric.eventually_nhds_iff.mp m
  obtain ⟨q,f,j⟩ := exists_rat_btwn (lt_min b (lt_add_of_pos_right t k))
  obtain ⟨u,w⟩ := lt_min_iff.mp j
  exact ⟨q,a.trans f,u,g.trans_lt (pow_lt_pow_left₀ f a.le (by omega)),
    o (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr f)]; linarith)⟩
end FormalResearch.Discrete.Paths.Fan
