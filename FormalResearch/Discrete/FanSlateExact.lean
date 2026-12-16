import FormalResearch.Discrete.FanSlateSplit

/-!
# Sharp sparse-copy growth at the critical alphabet
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem slate_joint (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (h : slateSparse U.card W.card J.card) :
    SpreadAt A (2^U.card+1) (1/2)
      (slateConstant U.card (2^U.card+1)*gaugeFactor U.card W.card J.card) := by
  have d := card_pos.mpr r.nonempty
  obtain ⟨s,n,c,w,l⟩ := slate_split _ _ d h
  have b := rim_ceiling U.card (card_pos.mpr (show W.Nonempty from
    ⟨i,(cluster_shared r).2⟩)) d
  have z : (1/2:ℝ)^U.card ≤ 1/4 := by
    have u := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) a
    norm_num at u
    exact u
  have m : 2 ≤ 2^U.card+1 := Nat.add_le_add_right (one_le_pow₀ (by decide)) 1
  intro V _ size p R e
  exact slate_main r e n c m b w size z (slate_unit U.card) l

theorem slate_canonical (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (h : slateSparse a b d) :
    SpreadAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2)
      (slateConstant a (2^a+1)*gaugeFactor a b d) := by
  obtain ⟨t,x,y⟩ := cluster_sizes d (a-1) (b-1)
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at x
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at y
  intro V _ size p R e
  have j := slate_joint (cluster_shape k (Nat.sub_le_sub_right w 1))
    (by rw [x];exact v) (by rwa [x,y,t]) (V:=V)
  rw [t,x,y] at j
  exact j size p R e

theorem slate_exact (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (h : slateSparse a b d)
    (o : Bool) :
    gaugeFactor a b d/16 ≤ cliffValue a b d o ∧
      cliffValue a b d o ≤ slateConstant a (2^a+1)*gaugeFactor a b d :=
  ⟨cliff_ternary v w k o,cliff_upper v w k o (slate_canonical v w k h)⟩

end FormalResearch.Discrete.Paths.Fan
