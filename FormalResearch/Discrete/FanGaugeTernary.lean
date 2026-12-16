import FormalResearch.Discrete.FanGaugeThree

/-!
# Uniform half-density construction for every ternary target
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

theorem gauge_ternary (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (n : 1 ≤ s) (c : C=s^J.card) (a : 2 ≤ U.card)
    (w : (W.card:ℝ)*(1/2)^U.card ≤ 4*C*s*(1+log C))
    (size : Fintype.card V ≤ 3) : Spread A p R (gaugeBudget 6 C) := by
  rcases eq_or_lt_of_le a with f|f
  swap
  · have z := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by omega : 3 ≤ U.card)
    exact gauge_joint r e n c (by norm_num) w size (by decide) (by norm_num)
      (by linarith only [z])
  have a' := f.symm
  have k : 1 ≤ C := by rw [c];exact one_le_pow₀ n
  have z := gauge_budget (by norm_num : (1:ℝ) ≤ 6) k
  by_cases b : ∃ y, 1/2 ≤ brushCol R (p 1) y ∧ gaugeCut U.card W.card s ≤ (p 0).p y
  · obtain ⟨y,u,h⟩ := b
    exact spread_enlarge (gauge_high r e n u h) (c.symm.le.trans z.2.2)
  push Not at b
  have l : gaugeCut U.card W.card s ≤ 1/4 :=
    (gauge_price n r.size).2.1.trans (by rw [a'];norm_num)
  have small (y) (h : 1/2 < brushCol R (p 1) y) : (p 0).p y < 1/4 :=
    (b y h.le).trans_le l
  obtain ⟨v,h⟩ := gauge_max (p 0) size
  norm_num at h
  have d : 0 < 1/2-brushCol R (p 1) v := by
    by_contra! t
    have q := (b v (by linarith only [t])).trans_le l
    linarith only [q,h]
  have q := (brush_means p R).2.trans e
  obtain ⟨y,i,_,j,t,u⟩ := gauge_debt (M:=3) size q (by simpa using h) rfl d
  norm_num at t u
  rcases le_or_gt (4*(1/2-brushCol R (p 1) v)) (3*(brushCol R (p 1) y-1/2)) with m|m
  · exact gauge_regular r e n c (by norm_num) w
      (by rw [a'];linarith only [h]) rfl d (b y j.le).le j (by linarith only [u]) m
  obtain ⟨y',f,g,p',r',l',d'⟩ := gauge_third size q h rfl d i (small y j) small t m
  exact spread_enlarge (gauge_three r e a' h j g f p' r' l' d') z.1

end FormalResearch.Discrete.Paths.Fan
