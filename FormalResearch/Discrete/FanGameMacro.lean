import FormalResearch.Discrete.FanGameHub

/-!
# The endpoint belongs to the bounded regime
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ}

theorem game_large (r : ClusterRows A U W J i j)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (k : P*P^U.card ≤ 2*P-1)
    (v : 0 < δ) (l : 1/δ ≤ W.card)
    (m : ∀ B : V → Prop, gameMargin R B P (P^U.card) δ) :
    Spread A p R (exp (((U.card:ℝ)+1)*(M/δ)+1+4*M/(P*(1-P)))) := by
  have n : 1 ≤ W.card := card_pos.mpr ⟨_,(cluster_shared r).2⟩
  obtain ⟨x,y,h,q,g,d,t⟩ := game_hub hp pl e size k n v l m
  have u : P ≤ (1+(M:ℝ)/δ)*(p 1).mass (fun z => z=x) := by
    rw [Law.mass_single,add_mul,one_mul,div_mul_eq_mul_div]
    exact pl.le.trans (((one_le_div v).mpr g).trans (le_add_of_nonneg_left ((p 1).nn x)))
  have a : P^U.card ≤ (1+(0:ℝ))*(p 0).mass (fun z => R (sides x z)) := by
    rw [add_zero,one_mul]
    exact q
  have j' := sub_pos.mpr pl
  rw [← Law.mass_single] at t
  refine spread_box r hp e (by positivity) (by positivity) (by positivity) le_rfl
    (by positivity) u (Z:=fun z => R (sides z y)) d u a t ?_ ?_ ?_ ?_
  · rintro _ rfl
    exact ⟨rfl,h⟩
  · rintro _ _ _ _ rfl a
    exact a
  · rintro _ _ _ _ g rfl
    exact g
  have z : (W.card:ℝ)*(1/W.card) = 1 := by field_simp
  linarith only [z]

theorem game_upper (M : ℕ) (hp : 0 < P) (pl : P < 1) (na : 2 ≤ a)
    (k : P*P^a ≤ 2*P-1) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I]
      (A : Pattern 2 I E) (U W J : Finset I) (i j : I),
        ClusterRows A U W J i j → U.card = a → SpreadAt A M P C := by
  obtain ⟨δ,v,m⟩ := game_uniform M pl k
  let F := exp (((a:ℝ)+1)*(M/δ)+1+4*M/(P*(1-P)))
  refine ⟨max F (exp ((2*(1/δ)+1)*(2*M)+0+1)),?_⟩
  intro I E _ _ A U W J i j r h V _ size p R e
  rcases le_total (1/δ) (W.card:ℝ) with l|l
  · subst a
    exact spread_enlarge (game_large r hp pl e size k v l (m size R)) (le_max_left _ _)
  exact spread_enlarge (spread_short r hp pl e size l le_rfl (by omega)) (le_max_right _ _)

end FormalResearch.Discrete.Paths.Fan
