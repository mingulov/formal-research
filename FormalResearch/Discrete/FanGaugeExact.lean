import FormalResearch.Discrete.FanGaugeNecessary

/-!
# Sharp order for capped targets at exact half density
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

def gaugeConstant (M : ℕ) := gaugeBudget ((M:ℝ)*(M-1:ℕ)) 1

theorem gauge_constant (M : ℕ) (C : ℝ) :
    gaugeBudget ((M:ℝ)*(M-1:ℕ)) C = gaugeConstant M*C := by
  unfold gaugeConstant gaugeBudget
  ring

/-- The comparison is simultaneous in a,b,d. The prefactor may
depend only on the alphabet cap. A lower-bound test needs just
three letters, even in the wider range of the upper bound. -/
theorem gauge_exact (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m : 3 ≤ M) (l : M=3 ∨ (M:ℝ)*(M-1:ℕ)*(1/2)^U.card ≤ 3/4) :
    (∀ C, FiniteAt A M (1/2) C → gaugeFactor U.card W.card J.card ≤ 16*C) ∧
    SpreadAt A M (1/2) (gaugeConstant M*gaugeFactor U.card W.card J.card) := by
  refine ⟨fun _ g => gauge_required r (phase_weaken g m le_rfl),?_⟩
  obtain ⟨s,n,c,w⟩ := gauge_enough U.card W.card (card_pos.mpr r.nonempty)
  intro V _ size p R e
  rw [← gauge_constant]
  rcases l with u|u
  · subst M
    norm_num
    exact gauge_ternary r e n c a w size
  have t : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h : (1:ℝ) ≤ (M-1:ℕ) := by exact_mod_cast (show 1 ≤ M-1 by omega)
  exact gauge_joint r e n c (one_le_mul_of_one_le_of_one_le t h)
    w size (by omega) le_rfl u

/-- For exactly the ternary cap the constants are absolute.
The two widths in this statement are not shifted. -/
theorem gauge_canonical (v : 2 ≤ a) (b' : a ≤ b) (q : 1 ≤ d) :
    (∀ C, FiniteAt (clusterPattern d (a-1) (b-1)) 3 (1/2) C →
      gaugeFactor a b d ≤ 16*C) ∧
    SpreadAt (clusterPattern d (a-1) (b-1)) 3 (1/2) (gaugeConstant 3*gaugeFactor a b d) := by
  obtain ⟨t,x,y⟩ := cluster_sizes d (a-1) (b-1)
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at x
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at y
  have l := gauge_exact (cluster_shape q (Nat.sub_le_sub_right b' 1))
    (by rw [x];exact v) le_rfl (Or.inl rfl)
  rw [t,x,y] at l
  exact l

end FormalResearch.Discrete.Paths.Fan
