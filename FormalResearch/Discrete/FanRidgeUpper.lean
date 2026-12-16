import FormalResearch.Discrete.FanRidgeScales

/-!
# The upper side of the mixed-price threshold
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

def ridgeConstant (a : ℕ) (ε : ℝ) :=
  let α := ridgeAlpha (2^a+1) ((1/2)^a) ε
  ridgeBill a (1/α) (32/α)

/-- At the last fixed-safe cap, retain both copy prices. The
constants are independent of long width and copy count. -/
theorem ridge_upper (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (n : 0 < ε) (l : ε ≤ P) (g : P+ε ≤ Q) (j : Q ≤ (1/2)^U.card)
    (b : 2*P+((2:ℝ)^U.card-1)*Q+ε ≤ 1) :
    SpreadAt A (2^U.card+1) (1/2) (ridgeConstant U.card ε *
      ridgeRate ((1/2)^U.card) P Q (gaugeIndex W.card) J.card) := by
  let u : ℝ := (1/2)^U.card
  let M : ℕ := 2^U.card+1
  let α := ridgeAlpha M u ε
  have w : u ≤ 1/4 := by
    have k := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) a
    norm_num at k
    exact k
  have m : 1 ≤ M := Nat.le_add_left _ _
  have z : ((M:ℝ)-1)*Q ≤ 1 := by
    unfold M
    push_cast
    rw [add_sub_cancel_right]
    have i := rim_power U.card
    push_cast at i
    exact (mul_le_mul_of_nonneg_left j (by positivity)).trans_eq i
  have t : 2*P+((M:ℝ)-2)*Q+ε ≤ 1 := by
    unfold M
    push_cast
    linarith only [b]
  obtain ⟨i,k,h⟩ := ridge_alpha m (by positivity : 0 < u) w n
    (by unfold u;linarith only [l,g,j,n]) (α:=α) rfl
  have r' : 1 ≤ W.card := card_pos.mpr ⟨_,(cluster_shared r).2⟩
  obtain ⟨τ,y,o,s,x,q,c,d,v,p'⟩ := ridge_scale r' rfl i k
  intro V _ size p R e
  have f := ridge_edge e size n l g j w t z o s i h
  exact ridge_sampler r e f (n.trans_le l) (by linarith only [g,n]) j y o s x q c d v p'

end FormalResearch.Discrete.Paths.Fan
