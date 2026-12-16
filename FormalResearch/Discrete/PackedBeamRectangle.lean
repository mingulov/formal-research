import FormalResearch.Discrete.PackedBeamWeighted

/-!
# A second interpolation in inverse scale
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

def beamWeight (w : Kˣ → K → K) := ∑ u, beamMass (w u)

def beamSlice (w : Kˣ → K → K) (a : ℕ) (u : Kˣ) :=
  ∑ v, w u v*v^a

/-- First exponent of each consecutive run, plus nine to keep indices natural. -/
def beamStart (a : ℕ) :=
  if a=0 then 0 else if a=1 then 9 else if a=2 then 8 else
  if a=8 ∨ a=13 ∨ a=14 ∨ a=19 ∨ a=20 ∨ a=24 ∨ a=25 ∨ a=26 then 12 else 10

def beamWind (u : K) (k : ℕ) := u^k/u^9

def BeamTests (w : Kˣ → K → K) :=
  ∀ a<29, ∀ j<29/(a+1), ∑ u, ∑ v, w u v*v^a*beamWind (u:K) (beamStart a+j)=0

theorem beam_outer {w : Kˣ → K → K} (p : BeamTests w)
    {a : ℕ} (x : a<29) (m : ∃ u, beamSlice w a u≠0) :
    29/(a+1)<beamMass (beamSlice w a) := by
  let g (u : Kˣ) := beamSlice w a u*beamWind (u:K) (beamStart a)
  have h (u : Kˣ) : g u≠0 ↔ beamSlice w a u≠0 := by
    have e : beamWind (u:K) (beamStart a)≠0 :=
      div_ne_zero (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ u.ne_zero)
    exact ⟨fun z => (mul_ne_zero_iff.mp z).1,fun z => mul_ne_zero z e⟩
  have y : beamMass g=beamMass (beamSlice w a) := by simp only [beamMass,h]
  rw [← y]
  obtain ⟨u,n⟩ := m
  refine beam_strict (x:=fun v : Kˣ => (v:K)) Units.val_injective ?_ ⟨u,(h u).mpr n⟩
  intro j t
  refine Eq.trans ?_ (p a x j t)
  apply sum_congr rfl
  intro z _
  unfold g
  rw [beamSlice,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro v _
  rw [beamWind,beamWind,pow_add]
  ring

end FormalResearch.Discrete.Tight.Packed
