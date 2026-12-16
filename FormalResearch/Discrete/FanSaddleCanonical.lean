import FormalResearch.Discrete.FanSaddleUpper

/-!
# A bounded price of independence for every copy count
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

/-- Upper and lower tests with constants depending only on the
short width. Widths and copy counts are unshifted. -/
theorem saddle_canonical (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (m' : m=2^a-1) :
    (∀ C, FiniteAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C →
      saddleFit m a b d (saddleLoss a m*C)) ∧
    (∀ C, saddleFit m a b d C →
      SpreadAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) (saddleConstant a m*C)) := by
  obtain ⟨t,x,y⟩ := cluster_sizes d (a-1) (b-1)
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at x
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at y
  have h : m+1=2^a := by rw [m'];exact Nat.sub_add_cancel (one_le_pow₀ (by decide))
  have j : m+2=2^a+1 := by omega
  have r := cluster_shape k (Nat.sub_le_sub_right w 1)
  constructor
  · intro C F
    rw [← j] at F
    have g := saddle_necessary r (by rwa [x]) (m:=m) (by rwa [x]) F
    rwa [x,y,t] at g
  intro C F V _ size p R e
  have g := saddle_upper r (by rwa [x]) (m:=m) (by rwa [x]) (C:=C)
    (by rwa [x,y,t]) (V:=V)
  rw [x,j] at g
  exact g size p R e

theorem saddle_product (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (m' : m=2^a-1)
    (f : FiniteAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C) :
    SpreadAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2)
      (saddleConstant a m * saddleLoss a m * C) := by
  rw [mul_assoc]
  have h := saddle_canonical v w k m'
  intro V _ size p R e
  exact h.2 _ (h.1 C f) size p R e

end FormalResearch.Discrete.Paths.Fan
