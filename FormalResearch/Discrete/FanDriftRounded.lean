import FormalResearch.Discrete.FanDriftExact

/-!
# Integer sampling at the nominal second threshold
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}
variable {ν ρ ζ σ : ℝ}

def driftCount (y : ℝ) (b : ℕ) := ⌊log (b:ℝ)/log y⌋₊
def driftValue (a : ℕ) (y : ℝ) (o : Bool) (b : ℕ) :=
  cliffValue a b (driftCount y b) o

theorem drift_rounded (p : 1 < y) : driftAim id (driftCount y) y 0 := by
  have i := log_pos p
  refine ⟨1+log y,le_add_of_nonneg_right i.le,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with b h
  have n := log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast h)
  have l := (le_div_iff₀ i).mp (Nat.floor_le (div_nonneg n i.le))
  have r := (div_lt_iff₀ i).mp (Nat.lt_floor_add_one (log (b:ℝ)/log y))
  simp only [id_eq,zero_mul,add_zero,driftCount]
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l,i]⟩

theorem drift_nominal (v : 2 ≤ a) (o : Bool)
    (p : 1 < y) (n : y < 2) (e : y^a=cliffBase a y) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      (((b:ℝ)/(log b)^2)^a*(log (log b))^a)/K ≤ driftValue a y o b ∧
        driftValue a y o b ≤ K*(((b:ℝ)/(log b)^2)^a*(log (log b))^a) := by
  simpa only [driftPeak,driftTail,zero_add,if_neg (by norm_num : ¬(2:ℝ)≤0),id_eq,
    driftValue] using drift_peak v tendsto_id p n e (drift_rounded p) o

end FormalResearch.Discrete.Paths.Fan
