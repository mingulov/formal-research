import FormalResearch.Quantum.SevenWalsh
import FormalResearch.Quantum.SevenTangent
import FormalResearch.Quantum.SevenPhaseCost

/-!
# A fixed-size necessary test on every quantum profile

Use all tangent tests in both pictures, plus a two-sided bound
on the imaginary coordinate. No dimension enters this relaxation.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


namespace Spectrum

def allowed (l : Spectrum) (t : ℝ) :=
  Tangent (delta l t) t ∧ 2*|l.i| ≤ (delta l t).f+(delta l t).g

def reverse (l : Spectrum) (t : ℝ) := l.walsh.dilate (1/Seven.h t)

structure Window (l : Spectrum) (t v : ℝ) : Prop where
  norm : l.h = 1
  price : l.cost = Seven.h t
  forward : l.allowed t
  backward : (l.reverse t).allowed v

end Spectrum

variable {t v : ℝ}

theorem Side.window (s : Side A B (h t)) (p : Pair t v) :
    (portrait A B).Window t v := by
  refine ⟨s.norm,s.portrait_cost,⟨s.tangent p.x0,s.phase t⟩,?_⟩
  have b : Side (dualA A B (h t)) (dualB A B (h t)) (h v) := by
    rw [p.dual]
    exact s.dual
  rw [Spectrum.reverse,← s.normalized_walsh]
  exact ⟨b.tangent p.y0,b.phase v⟩


end FormalResearch.Quantum.Renyi.Lower.Seven

