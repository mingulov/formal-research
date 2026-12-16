import FormalResearch.Discrete.FanSpreadFilters

/-!
# Two rectangular filters with a paid common intersection
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {X Z S' Y H : V → Prop} {x w z y t : ℝ}

theorem spread_right_cap (r : ClusterRows A U W J i j)
    (a : P^U.card ≤ y*(p 0).mass Y) (b : P^W.card ≤ t*(p 0).mass H)
    (k : I) : P^(paths A 0 k) ≤ spreadRight J j y t k*(p 0).mass
      (spreadLater J j Y H k) := by
  rw [later_price,r.rows,spreadRight,spreadLater]
  by_cases h : k = j
  · subst k
    simpa [r.separate] using b
  by_cases u : k ∈ J
  · simpa [h,u] using a
  simp [h,u,Law.mass,Law.av_const]

theorem spread_rectangle (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (a : 1 ≤ x) (b : 1 ≤ w) (c : 1 ≤ z) (u : 1 ≤ y) (v : 1 ≤ t)
    (f : P ≤ x*(p 1).mass X) (g : P ≤ w*(p 1).mass Z) (m : P ≤ z*(p 1).mass S')
    (n : P^U.card ≤ y*(p 0).mass Y) (l : P^W.card ≤ t*(p 0).mass H)
    (shared : ∀ s, S' s → X s ∧ Z s)
    (left : ∀ s t, 0 < (p 1).p s → 0 < (p 0).p t → X s → Y t → R (sides s t))
    (right : ∀ s t, 0 < (p 1).p s → 0 < (p 0).p t → Z s → H t → R (sides s t)) :
    Spread A p R ((x^U.card*w^W.card*z)*(y^J.card*t)) := by
  rw [← spread_total U W J i j]
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  refine spread_product hp e (spread_left_one U W i a b c) (spread_right_one J j u v)
    (spread_left_cap r hp pl a b c f g m) (spread_right_cap r n l) ?_
  intro k h kh s t ns nt ds dt
  rw [r.rows] at kh
  split_ifs at kh with j₁ j₂
  · refine left s t ns nt ?_ (by simpa [spreadLater,j₁] using dt)
    by_cases d : k = i
    · exact (shared s (by simpa [spreadEarlier,d] using ds)).1
    simpa [spreadEarlier,d,kh] using ds
  · refine right s t ns nt ?_ (by simpa [spreadLater,j₂,r.separate] using dt)
    by_cases d : k = i
    · exact (shared s (by simpa [spreadEarlier,d] using ds)).2
    have t : k ∉ U := fun h => d (mem_singleton.mp (r.shared ▸ mem_inter.mpr ⟨h,kh⟩))
    simpa [spreadEarlier,d,kh,t] using ds
  exact (notMem_empty _ kh).elim

end FormalResearch.Discrete.Paths.Fan
