import FormalResearch.Discrete.FanGameEdge

/-!
# Independent sampling from just one supported edge
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem game_point (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    {x y : V} {z w u t : ℝ} (h : R (sides x y))
    (nz : 1 ≤ z) (nw : 1 ≤ w) (nu : 1 ≤ u) (nt : 1 ≤ t)
    (s : P ≤ z*(p 1).p x) (g : P ≤ w*brushCol R (p 1) y)
    (f : P^U.card ≤ u*brushRow R (p 0) x) (l : P^W.card ≤ t*(p 0).p y) :
    Spread A p R (z^(U.card-1)*((w^(W.card-1)*z)*(u^J.card*t))) := by
  let Y := fun v => R (sides x v)
  let H := fun v => v=y
  have m : permitFibre R Y x := fun _ a => a
  have n : permitFibre R H x := fun v a => (show v=y from a).symm ▸ h
  rw [← Law.mass_single] at l s
  refine permit_five_sufficient r hp e ⟨Y,H,z,w,z,u,t,nz,nw,nz,nu,nt,?_,?_,?_,f,l,?_⟩
  · refine s.trans (mul_le_mul_of_nonneg_left ((p 1).mass_le ?_) (zero_le_one.trans nz))
    rintro _ rfl
    exact m
  · refine g.trans (mul_le_mul_of_nonneg_left
      ((p 1).mass_le (A:=fun v => R (sides v y)) ?_) (zero_le_one.trans nw))
    intro v a t e
    exact (show t=y from e).symm ▸ a
  · refine s.trans (mul_le_mul_of_nonneg_left ((p 1).mass_le ?_) (zero_le_one.trans nz))
    rintro _ rfl
    exact ⟨m,n⟩
  exact le_of_eq (by ring)

theorem game_upgrade (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (h : gameEdge p R P U.card W.card J.card C) :
    Spread A p R (C^U.card) := by
  obtain ⟨x,y,z,w,u,t,j',nz,nw,nu,nt,s,g,f,l,b⟩ := h
  have v := one_le_pow₀ (n:=W.card-1) nw
  have a := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=J.card) nu) nt
  have k : z ≤ C := by
    refine le_trans ?_ b
    exact le_trans (le_mul_of_one_le_left (zero_le_one.trans nz) v)
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans v) (zero_le_one.trans nz)) a)
  have n : 1 ≤ U.card := card_pos.mpr ⟨_,(cluster_shared r).1⟩
  refine spread_enlarge (game_point r hp e j' nz nw nu nt s g f l) ?_
  calc
    _ ≤ C^(U.card-1)*C := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans nz) k _) b
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le v nz) a))
      (pow_nonneg (zero_le_one.trans (nz.trans k)) _)
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel n]

theorem game_compare (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) (v : Atomic A p R C) :
    Spread A p R (((Fintype.card V:ℝ)^2*C)^U.card) :=
  game_upgrade r hp e (game_edge r hp e v)

end FormalResearch.Discrete.Paths.Fan
