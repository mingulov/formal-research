import FormalResearch.Discrete.FanRidgeLower

/-!
# The mixed-price threshold on canonical patterns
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

def ridgeSlack (m : ℕ) (P Q : ℝ) := min P (min (Q-P) (1-(2*P+m*Q)))

theorem ridge_canonical (v : 2 ≤ a) (w : a ≤ b) (q : 1 ≤ d)
    (m' : m+1=2^a) (p : 0 < P) (g : P < Q) (h : Q ≤ (1/2)^a) :
    (2*P+m*Q < 1 →
      SpreadAt (clusterPattern d (a-1) (b-1)) (m+2) (1/2)
        (ridgeConstant a (ridgeSlack m P Q)*ridgeRate ((1/2)^a) P Q (gaugeIndex b) d)) ∧
    (1 < 2*P+m*Q →
      ∀ C, FiniteAt (clusterPattern d (a-1) (b-1)) (m+2) (1/2) C →
        ridgeFloor ((1/2)^a) P Q (gaugeIndex b) a d ≤
          ridgeLax m a (ridgeWidth a m P Q)*C) := by
  obtain ⟨t,x,y⟩ := cluster_sizes d (a-1) (b-1)
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at x
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at y
  have r := cluster_shape q (Nat.sub_le_sub_right w 1)
  constructor
  · intro z V _ size p' R f
    let ε := ridgeSlack m P Q
    have i : 0 < ε := lt_min p (lt_min (sub_pos.mpr g) (sub_pos.mpr z))
    have l : ε ≤ P := min_le_left _ _
    have k : ε ≤ Q-P := (min_le_right _ _).trans (min_le_left _ _)
    have j : ε ≤ 1-(2*P+m*Q) := (min_le_right _ _).trans (min_le_right _ _)
    have b : (m:ℝ)+1=2^a := by exact_mod_cast m'
    have z' := ridge_upper r (by rwa [x]) i l (by linarith only [k] : P+ε ≤ Q)
      (by rwa [x]) (by rw [x];linarith only [j,congrArg (fun t => t*Q) b])
      (V:=V) (by rw [x,← m'];exact size) p' R f
    rw [x,y,t] at z'
    exact z'
  intro z C F
  have j := ridge_lower r (by rwa [x]) (m:=m) (by rwa [x]) p g
    (by rwa [x]) z rfl F
  rw [x,y,t] at j
  exact j

end FormalResearch.Discrete.Paths.Fan
