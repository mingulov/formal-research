import FormalResearch.Discrete.FanRimJoint

/-!
# The ternary profile up through the penultimate safe cap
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

theorem rim_power (a : ℕ) : ((2^a:ℕ):ℝ)*(1/2)^a = 1 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

/-- Up to a prefactor depending only on short width a, the
ternary profile holds at every cap through 2^a, for every d. -/
theorem rim_exact (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m : 3 ≤ M) (u : M ≤ 2^U.card) :
    (∀ C, FiniteAt A M (1/2) C → gaugeFactor U.card W.card J.card ≤ 16*C) ∧
    SpreadAt A M (1/2)
      (rimConstant U.card (2^U.card)*gaugeFactor U.card W.card J.card) := by
  refine ⟨fun _ v => gauge_required r (phase_weaken v m le_rfl),?_⟩
  intro V _ size p R e
  exact rim_joint r a (by omega) (rim_power _) (size.trans u) p R e

theorem rim_canonical (v : 2 ≤ a) (w : a ≤ b) (q : 1 ≤ d)
    (m : 3 ≤ M) (u : M ≤ 2^a) :
    (∀ C, FiniteAt (clusterPattern d (a-1) (b-1)) M (1/2) C → gaugeFactor a b d ≤ 16*C) ∧
    SpreadAt (clusterPattern d (a-1) (b-1)) M (1/2)
      (rimConstant a (2^a)*gaugeFactor a b d) := by
  obtain ⟨t,x,y⟩ := cluster_sizes d (a-1) (b-1)
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at x
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at y
  have h := rim_exact (cluster_shape q (Nat.sub_le_sub_right w 1))
    (by rw [x];exact v) m (by rw [x];exact u)
  rw [t,x,y] at h
  exact h

end FormalResearch.Discrete.Paths.Fan
