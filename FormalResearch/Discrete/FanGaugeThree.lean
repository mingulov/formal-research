import FormalResearch.Discrete.FanGaugePair

/-!
# Three columns pay either as a pair or in two separate roles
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

variable {v y' z' : V}

theorem gauge_three (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (a : U.card=2) (h : 1 ≤ 3*(p 0).p v)
    (f : 1/2 < brushCol R (p 1) y') (g : 1/2 < brushCol R (p 1) z')
    (n : y' ≠ z') (t : 1/12 ≤ (p 0).p z') (b : 1/8 ≤ (p 0).p y')
    (l : 1/4 ≤ (p 0).p y'+(p 0).p z')
    (d : 1/2-brushCol R (p 1) v ≤ brushCol R (p 1) y'-1/2) :
    Spread A p R 768 := by
  let X := fun u => R (sides u v)
  let Y := fun u => R (sides u y')
  let Z := fun u => R (sides u z')
  change 1/2 < (p 1).mass Y at f
  change 1/2 < (p 1).mass Z at g
  change 1/2-(p 1).mass X ≤ (p 1).mass Y-1/2 at d
  have q : 1/12 ≤ (p 0).p y' := by linarith only [b]
  rcases le_or_gt (1/8) ((p 1).mass (fun u => Y u ∧ Z u)) with m|m
  · rw [gauge_pair_mass _ n] at l
    refine gauge_cheap r e a l m (by linarith only [m] :
      1/16 ≤ (p 1).mass (fun u => Y u ∧ Z u)) f.le q (fun _ s => ⟨s,s.1⟩) ?_
    rintro u y s (rfl|rfl)
    · exact s.1
    exact s.2
  have s := spread_overlap (p 1) Y Z
  have k : 1/8 ≤ (p 1).mass X := by linarith only [s,f,g,d,m]
  have w : 1/4 ≤ (p 0).mass (fun x => x=v) := by rw [Law.mass_single];linarith only [h]
  rcases le_or_gt (1/16) ((p 1).mass (fun u => X u ∧ Y u)) with z|z
  · exact gauge_cheap r e a w k z f.le q (fun _ s => s)
      (fun _ _ v t => t.symm ▸ v)
  have y : 1/16 ≤ (p 1).mass (fun u => X u ∧ Z u) := by
    linarith only [gauge_triangle (p 1) X Y Z,s,f,g,d,m,z]
  exact gauge_cheap r e a w k y g.le t (fun _ s => s)
    (fun _ _ v t => t.symm ▸ v)

end FormalResearch.Discrete.Paths.Fan
