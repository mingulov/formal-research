import FormalResearch.Quantum.SixReduction

/-!
# The reflected cuts cannot just be dropped

This point is in the one-sided linear relaxation at squared bias
one quarter. It is not a quantum counterexample: its reflected
profile even violates one of the basic commutator inequalities.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def fake : Spectrum := ⟨1,164/448,54/448,32/448,54/448,32/448,54/448,25/448⟩

theorem direct_cuts_fail :
    fake.h = 1 ∧ fake.cost = h (1/4) ∧ 32 < fake.cost*fake.cost ∧
    fake.Cuts (1/4) ∧ h (1/4 * (1/4)) < fake.inner fake ∧
    fake.walsh.x-2*fake.walsh.y+fake.walsh.z = -1/16 ∧ ¬ fake.Window fake.cost := by
  refine ⟨rfl,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals try norm_num [fake,Spectrum.cost,Spectrum.inner,Spectrum.walsh,h,cubicGram,reverseGram]
  intro s
  have f := s.reverse.y
  norm_num [Spectrum.dilate,Spectrum.cost,Spectrum.walsh,fake] at f

end FormalResearch.Quantum.Renyi.Lower.Six
