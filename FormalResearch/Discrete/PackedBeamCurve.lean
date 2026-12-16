import FormalResearch.Discrete.PackedBeamLines

/-!
# The full quantitative six-point obstruction
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [Algebra Trice K] [CharP K 3] {s : ℕ}

/-- The actual ordered distinct failures of a six-term prefix and a single
arbitrary ternary side symbol, with no polynomial or degree condition. -/
def beamFailures (β : K ≃ₗ[Trice] Signal (2*s)) (f : K → Trice) :=
  #{x : Fin 6 → K | (∑ i, curve β 2 (x i)=0) ∧ Function.Injective x ∧ ∑ i, f (x i)=0}

theorem beam_curve (β : K ≃ₗ[Trice] Signal (2*s)) (f : K → Trice) :
    (beamFailures β f=0 ∨ 4320≤beamFailures β f) ∧
    (4∣2*s → 2*(3^(2*s)*(3^(2*s)-1))≤3*beamFailures β f) ∧
    (6∣2*s → 100*(3^(2*s)*(3^(2*s)-1))≤2457*beamFailures β f) := by
  have e (x : Fin 6 → K) : ∑ i, curve β 2 (x i)=0 ↔ Moments x :=
    ⟨curve_moments β (by decide) x,norm_prefix_zero (l:=2) β x⟩
  have w := beam_gap f
  unfold PivotBad at w
  rw [Fintype.card_subtype] at w
  simp only [beamFailures,e]
  exact ⟨w,fun d => beam_four β d f,fun d => beam_six β d f⟩

end FormalResearch.Discrete.Tight.Packed
