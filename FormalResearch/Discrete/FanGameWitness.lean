import FormalResearch.Discrete.FanClonePair
import FormalResearch.Discrete.FanGameCyclic

/-!
# One fixed finite target already forces exponential loss below the threshold
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem game_rational {m : ℕ} [NeZero m] (n : 0 ≤ h) (l : h ≤ 1)
    {x : ℚ} (e : (x:ℝ) = h) : RationalLaw (gameLaw m (coin h n l)) := by
  rintro ⟨b,j⟩
  cases b
  · exact ⟨(1-x)*(m:ℚ)⁻¹,by push_cast; rw [e];simp [gameLaw,Law.independent,coin,uniform]⟩
  exact ⟨x*(m:ℚ)⁻¹,by push_cast; rw [e];simp [gameLaw,Law.independent,coin,uniform]⟩

theorem game_target (hp : 0 < P) (pl : P < 1) (na : 1 ≤ a)
    (low : 2*P-1 < P*P^a) :
    ∃ (V : Type) (_ : Fintype V) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
      Paths.density p R = P ∧ ¬gameFree p R P a ∧
        (∀ x : ℚ, (x:ℝ) = P → ∀ j, RationalLaw (p j)) := by
  have l : P^a ≤ P := by simpa using pow_le_pow_of_le_one hp.le pl.le na
  obtain ⟨m,z,S,n,b,g⟩ := game_fraction hp pl (pow_pos hp a) l low
  let _ : NeZero m := ⟨z.ne'⟩
  obtain ⟨h,β,q,t,r,s,v,w,d,E,F⟩ := game_parameters pl l n b g
  let first := gameLaw m (coin h (hp.trans q).le t.le)
  let last := gameLaw m (coin β r.le s.le)
  refine ⟨GameLetter m,inferInstance,sides first last,gameRel S,
    (game_density _ _ _ _ S).trans d,?_,?_⟩
  swap
  · intro x hx
    let y : ℚ := S.card/(m:ℚ)
    let b := min ((x^a-y)/2) ((1-x)/2)
    have B : (b:ℝ) = β := by
      unfold b y
      rw [E]
      push_cast
      rw [hx]
    let f := (1-b-x)/(1-b-(b+(1-b)*y))
    have G : (f:ℝ) = h := by
      unfold f y
      rw [F]
      push_cast
      rw [hx,B]
    intro j
    fin_cases j
    · exact game_rational r.le s.le B
    exact game_rational (hp.trans q).le t.le G
  rintro ⟨x,y,j,_,_,u,c⟩
  change P ≤ brushCol _ first y at c
  change P^a ≤ brushRow _ last x at u
  unfold first at c
  rw [game_columns] at c
  split at c
  · rename_i k
    have p : x.1 = true := by simpa [gameRel,sides,k] using j
    unfold last at u
    rw [game_rows _ _ _ _ p] at u
    exact v.not_ge u
  exact w.not_ge c

theorem game_witness (hp : 0 < P) (pl : P < 1) (na : 1 ≤ a)
    (low : 2*P-1 < P*P^a) :
    ∃ (V : Type) (_ : Fintype V) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
      Paths.density p R = P ∧ ¬gameFree p R P a := by
  obtain ⟨V,_,p,R,e,n,_⟩ := game_target hp pl na low
  exact ⟨V,inferInstance,p,R,e,n⟩

theorem game_adversary (hp : 0 < P) (pl : P < 1) (na : 1 ≤ a)
    (low : 2*P-1 < P*P^a) :
    ∃ (M : ℕ) (K : ℝ), 1 < K ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
        (U W J : Finset I) (i j : I) (C : ℝ), ClusterRows A U W J i j →
        U.card = a → FiniteAt A M P C → K^min J.card (W.card-1) ≤ (M:ℝ)^2*C := by
  obtain ⟨V,_,p,R,e,h⟩ := game_witness hp pl na low
  obtain ⟨K,k,u⟩ := game_unbounded hp e h
  exact ⟨Fintype.card V,K,k,fun A U W J i j C r n b =>
    u A U W J i j C r n (b le_rfl p R e)⟩

end FormalResearch.Discrete.Paths.Fan
