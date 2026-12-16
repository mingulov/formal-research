import FormalResearch.Discrete.FanClippedMass

/-!
# Exact individual prices above the switch

No assumptions on the alphabet, the shapes or overlaps of the
neighborhoods or the atom sizes. In this regime the mixed-price
test and the empty pin suffice for the exact optimum.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


def rowValue (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (d : ℕ) :=
  clippedValue (p 1) (rowMass p R) P d

theorem row_value_pos (hp : 0 < P) (e : Paths.density p R = P) (d : ℕ) :
    0 < rowValue p R P d :=
  clipped_pos (b₀:=rowMass p R) hp (fun _ => Law.mass_nonneg _ _) ((row_mean p R).trans e) d

theorem clipped_necessary (r : Rectangle D {i} J) (hp : 0 < P) (e : Paths.density p R = P)
    (h : Atomic D p R C) : (rowValue p R P J.card)⁻¹ ≤ C := by
  have v := row_cover r e h
  have t := cap_ge_one h
  have f : (p 1).av (fun v => min (P^J.card) (rowMass p R v ^ J.card)) =
      P^J.card * clippedMean (p 1) (rowMass p R) P J.card := by
    rw [clippedMean,← Law.av_scale]
    apply Law.av_congr
    intro x _
    rw [mul_min_of_nonneg _ _ (pow_nonneg hp.le _),mul_one,div_pow,
      mul_div_cancel₀ _ (pow_pos hp _).ne']
  rw [f,mul_left_comm C,mul_comm P] at v
  have k := le_of_mul_le_mul_left v (pow_pos hp _)
  rw [inv_le_iff_one_le_mul₀ (row_value_pos hp e _),rowValue,clippedValue,
    mul_min_of_nonneg _ _ (zero_le_one.trans t),mul_one,← mul_div_assoc]
  exact le_min t ((le_div_iff₀ hp).mpr (by rwa [one_mul]))

theorem clipped_exact (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (f : FullMixed J.card P) (e : Paths.density p R = P) :
    Atomic D p R C ↔ (rowValue p R P J.card)⁻¹ ≤ C := by
  refine ⟨clipped_necessary r hp e,?_⟩
  intro k
  refine enlarge (star_prepaid r hp pl (row_value_pos hp e _) e ?_) k
  exact clipped_prepaid (G:=fun v y => hit R y v) hd hp pl f ((row_mean p R).trans e)
end FormalResearch.Discrete.Paths.Fan
