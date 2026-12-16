import FormalResearch.Discrete.FanJumpBlocks

/-!
# The true density of the table

The actual average degree differs only slightly from C=H+S.
Keeping the difference, rather than rounding it away, matters
when taking a large power.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ} {n H S C T L : ℝ} {p : Fin 2 → Law (JumpLabel N)}

def jumpMean (n N H S C T : ℝ) := C - (H*S+N*C*(S-T))/n

def jumpCurve (N H S T L : ℝ) (d : ℕ) :=
  H/L + (S/L)^d + N*(T/L)^d

theorem jump_rows (a : JumpBlocks p n H S C T) :
    rowMass p (jumpTable N) = jumpVector N 1 (S/n) (T/n) := by
  funext v
  have b (x : Unit ⊕ Fin N) : rowMass p (jumpTable N) (.inr x) = (p 0).p (.inr x) := by
    unfold rowMass
    have e : (fun y => hit (jumpTable N) y (.inr x)) = (fun y => y = .inr x) := by
      funext y
      change ((Sum.inr x : JumpLabel N) = .inl () ∨ y = .inr x) = _
      simp
    rw [e,Law.mass_single]
  rcases v with v|v
  · cases v
    unfold rowMass
    have e : (fun y => hit (jumpTable N) y (.inl ())) = (fun _ => True) := by
      funext y
      change ((Sum.inl () : JumpLabel N) = .inl () ∨ y = .inl ()) = _
      simp
    rw [e]
    simp [jumpVector,Law.mass,Law.av_const]
  rw [b,a.2]
  cases v <;> rfl

theorem jump_density (a : JumpBlocks p n H S C T) (y : 0 < n) (c : H + S = C) :
    Paths.density p (jumpTable N) = jumpMean n N H S C T/n := by
  rw [← row_mean]
  change (p 1).av (rowMass p (jumpTable N)) = _
  rw [jump_rows a,Law.av,a.1]
  simp only [Fintype.sum_sum_type,Fintype.card_unit,Nat.cast_one,jumpVector,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,jumpMean]
  rw [← c]
  field_simp
  ring

theorem jump_dedicated (a : JumpBlocks p n H S C T) (y : 0 < n) (l : 0 < L)
    (b : L ≤ n-S-N*T) :
    Dedicated p (jumpTable N) (L/n) := by
  refine ⟨fun _ => Or.inr rfl,?_⟩
  intro v
  have u := div_pos l y
  rw [tagRatio,jump_rows a,a.2]
  rcases v with _|(_|_)
  · refine (mul_le_of_le_one_right u.le (min_le_left _ _)).trans ?_
    exact div_le_div_of_nonneg_right b y.le
  · rw [mul_comm]
    exact (le_div_iff₀ u).mp (min_le_right _ _)
  rw [mul_comm]
  exact (le_div_iff₀ u).mp (min_le_right _ _)

end FormalResearch.Discrete.Paths.Fan
