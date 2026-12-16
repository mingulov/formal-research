import FormalResearch.Discrete.FanGameGap

/-!
# The fixed-target dichotomy, with arbitrary growth of the two long parameters
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem game_instance (hp : 0 < P) (e : Paths.density p R = P) (h : gameFree p R P a) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I]
      (A : Pattern 2 I E) (U W J : Finset I) (i j : I),
        ClusterRows A U W J i j → U.card = a → Spread A p R C := by
  obtain ⟨x,y,o,v,w,m,n⟩ := h
  let z := max 1 (P/(p 1).p x)
  let t := max 1 (1/(p 0).p y)
  have s := (div_le_iff₀ v).mp (le_max_right 1 (P/(p 1).p x))
  have l := (div_le_iff₀ w).mp (le_max_right 1 (1/(p 0).p y))
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  refine ⟨z^(a-1)*(z*t),?_⟩
  intro I E _ _ A U W J i j r q
  subst a
  have f := game_point r hp e o (le_max_left _ (P/(p 1).p x)) (le_refl 1)
    (le_refl 1) (le_max_left _ (1/(p 0).p y)) s
    (by rw [one_mul];exact n) (by rw [one_mul];exact m)
    ((pow_le_one₀ hp.le pl).trans l)
  simpa only [one_pow,one_mul] using f

theorem game_unbounded (hp : 0 < P) (e : Paths.density p R = P)
    (h : ¬ gameFree p R P a) :
    ∃ K : ℝ, 1 < K ∧ ∀ {I E : Type} [Fintype I] [DecidableEq I]
      (A : Pattern 2 I E) (U W J : Finset I) (i j : I) (C : ℝ),
        ClusterRows A U W J i j → U.card = a → Atomic A p R C →
          K^min J.card (W.card-1) ≤ (Fintype.card V:ℝ)^2*C := by
  obtain ⟨K,k,b⟩ := game_gap h
  refine ⟨K,k,?_⟩
  intro I E _ _ A U W J i j C r n t
  subst a
  exact game_loss r hp e t k b

theorem game_instance_iff {m : ℕ} (hp : 0 < P) (e : Paths.density p R = P) :
    (∃ C : ℝ, ∀ d b : ℕ, 1 ≤ d → m ≤ b → Atomic (clusterPattern d m b) p R C) ↔
      gameFree p R P (m+1) := by
  constructor
  · rintro ⟨C,h⟩
    by_contra no
    obtain ⟨K,k,g⟩ := game_unbounded hp e no
    obtain ⟨j,l⟩ := pow_unbounded_of_one_lt ((Fintype.card V:ℝ)^2*C) k
    let b := m+j+1
    have hb : m ≤ b := by unfold b; omega
    have nb : 1 ≤ b := by unfold b; omega
    obtain ⟨d,u,w⟩ := cluster_sizes b m b
    have s := g _ _ _ _ _ _ C (cluster_shape nb hb) u (h b b nb hb)
    rw [d,w,Nat.add_sub_cancel,min_self] at s
    exact l.not_ge ((pow_le_pow_right₀ k.le (show j ≤ b by unfold b;omega)).trans s)
  intro h
  obtain ⟨C,t⟩ := game_instance hp e h
  exact ⟨C,fun d b n s => spread_atomic
    (t _ _ _ _ _ _ (cluster_shape n s) (cluster_sizes d m b).2.1)⟩

end FormalResearch.Discrete.Paths.Fan
