import FormalResearch.Discrete.FanSaddlePayment

/-!
# From independent test prices to a sharp cost bound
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
variable {u t τ σ ρ ε s x g : ℝ}

def saddleWallBill (a m : ℕ) (ε : ℝ) :=
  let α := ridgeAlpha (m+2) ((1/2)^a) ε
  max (ridgeBill a (1/α) (32/α)) (saddleBill a (saddleK (m+2) ε) (32/α))

theorem saddle_boot (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m' : m+1=2^U.card) (fit : saddleFit m U.card W.card J.card C)
    (n : 0 < ε) (l : ε ≤ P) (g : P+ε ≤ Q) (j : Q ≤ (1/2)^U.card)
    (b : 2*P+(m:ℝ)*Q ≤ 1+ε/16)
    (d : C < ((1/2)^U.card/P)^J.card)
    (f : ((1/2)^U.card/P)^J.card ≤ D)
    (h : gaugeIndex W.card*((1/2)^U.card/Q)^J.card ≤ D) :
    SpreadAt A (m+2) (1/2) (saddleWallBill U.card m ε*D) := by
  let u : ℝ := (1/2)^U.card
  let α := ridgeAlpha (m+2) u ε
  have w : u ≤ 1/4 := by
    have k := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) a
    norm_num at k
    exact k
  have s : 4 ≤ 2^U.card :=
    (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) a)
  have m0 : 5 ≤ m+2 := by omega
  have z : ((m+2:ℕ):ℝ)*u=1+u := by
    rw [show m+2=2^U.card+1 by omega]
    exact slate_unit _
  have y : 2*P+(((m+2:ℕ):ℝ)-2)*Q ≤ 1+ε/16 := by
    push_cast
    linarith only [b]
  obtain ⟨i,k,h'⟩ := ridge_alpha (show 1 ≤ m+2 by omega) (by positivity : 0 < u)
    w n (by unfold u;linarith only [l,g,j,n]) (α:=α) rfl
  have r' : 1 ≤ W.card := card_pos.mpr ⟨_,(cluster_shared r).2⟩
  obtain ⟨τ,L',o,s',x,q,c,D',v,J'⟩ := ridge_scale r' rfl i k
  have t := zero_lt_one.trans_le q
  have p := zero_lt_one.trans_le x
  have F := zero_lt_one.trans_le fit.1
  have G : C ≤ D := d.le.trans f
  have K : 0 < saddleK (m+2) ε := by unfold saddleK;positivity
  intro V _ size p' R e
  by_cases H : ridgeEdge R (p' 1) (p' 0) u P Q τ α
  · refine spread_enlarge (ridge_sampler r e H (n.trans_le l) (by linarith only [g,n])
      j L' o s' x q c D' v J') (le_trans ?_
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (F.le.trans G)))
    exact mul_le_mul_of_nonneg_left (max_le f h) (le_trans (by positivity) (le_max_right _ _))
  have wall : SaddleWall R (p' 1) (p' 0) (m+2) u P Q τ α ε :=
    ⟨size,m0,n,l,g,j,w,z,y,o,s',i,h',(brush_means p' R).2.trans e,
      (brush_means p' R).1.trans e,H⟩
  refine spread_enlarge (saddle_payment r e fit wall rfl L' v rfl K q D' d) (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (F.le.trans G)))
  exact mul_le_mul_of_nonneg_left G (le_trans (by positivity) (le_max_left _ _))

end FormalResearch.Discrete.Paths.Fan
