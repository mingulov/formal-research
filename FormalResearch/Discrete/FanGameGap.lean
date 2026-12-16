import FormalResearch.Discrete.FanGamePoint

/-!
# A single edge or exponential loss on a fixed finite target
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def gameFree (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (a : ℕ) :=
  ∃ x y, R (sides x y) ∧ 0 < (p 1).p x ∧ 0 < (p 0).p y ∧
    P^a ≤ brushRow R (p 0) x ∧ P ≤ brushCol R (p 1) y

theorem game_gap (h : ¬ gameFree p R P a) :
    ∃ r : ℝ, 1 < r ∧ ∀ x y, R (sides x y) → 0 < (p 1).p x → 0 < (p 0).p y →
      r * brushRow R (p 0) x ≤ P^a ∨ r * brushCol R (p 1) y ≤ P := by
  have t : ∀ᶠ r : ℝ in 𝓝[>] 1,
      ∀ x y, R (sides x y) → 0 < (p 1).p x → 0 < (p 0).p y →
        r * brushRow R (p 0) x ≤ P^a ∨ r * brushCol R (p 1) y ≤ P := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    have u (z : ℝ) : Tendsto (fun r => r*z) (𝓝[>] (1:ℝ)) (𝓝 z) := by
      have q : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [one_mul] using q.mul (tendsto_const_nhds (x:=z))
    rcases lt_or_ge (brushRow R (p 0) x) (P^a) with v|v
    · exact ((u _).eventually_lt tendsto_const_nhds v).mono
        (fun _ b _ _ _ => Or.inl b.le)
    rcases lt_or_ge (brushCol R (p 1) y) P with z|z
    · exact ((u _).eventually_lt tendsto_const_nhds z).mono
        (fun _ b _ _ _ => Or.inr b.le)
    exact Eventually.of_forall fun _ g i j => (h ⟨x,y,g,i,j,v,z⟩).elim
  have k : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  exact (k.and t).exists

theorem game_loss (r : ClusterRows A U W J i j) (hp : 0 < P) (e : Paths.density p R = P)
    (v : Atomic A p R C) (l : 1 < K)
    (h : ∀ x y, R (sides x y) → 0 < (p 1).p x → 0 < (p 0).p y →
      K * brushRow R (p 0) x ≤ P^U.card ∨ K * brushCol R (p 1) y ≤ P) :
    K^min J.card (W.card-1) ≤ (Fintype.card V:ℝ)^2*C := by
  obtain ⟨x,y,z,w,u,t,o,nz,nw,nu,nt,b,c,d,g,h'⟩ := game_edge r hp e v
  have nx := pos_of_mul_pos_right (hp.trans_le b) (zero_le_one.trans nz)
  have ny := pos_of_mul_pos_right ((pow_pos hp _).trans_le g) (zero_le_one.trans nt)
  have a := one_le_pow₀ (n:=W.card-1) nw
  have m := one_le_pow₀ (n:=J.card) nu
  have i := one_le_mul_of_one_le_of_one_le a nz
  have j := one_le_mul_of_one_le_of_one_le m nt
  refine le_trans ?_ h'
  rcases h x y o nx ny with q|q
  · have p := pos_of_mul_pos_right ((pow_pos hp _).trans_le d) (zero_le_one.trans nu)
    have t := le_of_mul_le_mul_right (q.trans d) p
    exact le_trans (pow_le_pow_right₀ l.le (min_le_left _ _))
      ((pow_le_pow_left₀ (zero_le_one.trans l.le) t _).trans
        ((le_mul_of_one_le_right (zero_le_one.trans m) nt).trans
          (le_mul_of_one_le_left (zero_le_one.trans j) i)))
  have p := pos_of_mul_pos_right (hp.trans_le c) (zero_le_one.trans nw)
  have t := le_of_mul_le_mul_right (q.trans c) p
  exact le_trans (pow_le_pow_right₀ l.le (min_le_right _ _))
    ((pow_le_pow_left₀ (zero_le_one.trans l.le) t _).trans
      ((le_mul_of_one_le_right (zero_le_one.trans a) nz).trans
        (le_mul_of_one_le_right (zero_le_one.trans i) j)))

end FormalResearch.Discrete.Paths.Fan
