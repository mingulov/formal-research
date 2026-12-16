import FormalResearch.Discrete.PackedPeakAll

/-!
# One and two checks in the original ordered predicate
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3]
  {T : K →+ Trice} {f g : K → Trice} {A B C D : K}

def peakBundle (f g : K → Trice) (z : K) : Signal 2 := ![f z,g z]

omit [Field K] [CharP K 3] in
theorem peak_mass_one (u : K → Trice) :
    stripMass (fun z (_ : Fin 1) => u z) 0=stripMass u 0 := by
  unfold stripMass
  apply sum_congr rfl
  intro z _
  have a : (fun _ : Fin 1 => u z)=(0 : Signal 1) ↔ u z=0 :=
    ⟨fun h => congrFun h 0,fun h => funext (fun _ => h)⟩
  simp only [stripWeight,a]

omit [Field K] [CharP K 3] in
theorem peak_mass_two (u v : K → Trice) :
    stripMass (peakBundle u v) 0=peakZeros u v := by
  unfold stripMass peakZeros
  apply sum_congr rfl
  intro z _
  have a : peakBundle u v z=0 ↔ u z=0 ∧ v z=0 := by
    refine ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,?_⟩
    rintro ⟨a,b⟩
    funext j
    fin_cases j <;> simp [peakBundle,a,b]
  simp only [stripWeight,a]

theorem peak_cost_one (q : Fintype.card K=729) (p : PeakRep T f A B) :
    Fintype.card (SixReturns K)+728*defectTotal f=
      Fintype.card (SixReturns K)*stripMass (peakForm T A B) 0 := by
  have d := peak_ordered q (f:=fun z (_ : Fin 1) => f z) (A:=fun _ => A)
    (B:=fun _ => B) (fun _ => p)
  unfold peakForms at d
  rw [strip_scalar_miss,peak_mass_one] at d
  exact d

theorem peak_cost_two (q : Fintype.card K=729) (p : PeakRep T f A B) (u : PeakRep T g C D) :
    Fintype.card (SixReturns K)+728*stripMiss 2 (peakBundle f g)=
      Fintype.card (SixReturns K)*peakZeros (peakForm T A B) (peakForm T C D) := by
  have a : ∀ j, PeakRep T (fun z => peakBundle f g z j) (![A,C] j) (![B,D] j) := by
    intro j
    fin_cases j
    · exact p
    exact u
  have e : peakForms T ![A,C] ![B,D]=peakBundle (peakForm T A B) (peakForm T C D) := by
    funext z j
    fin_cases j <;> rfl
  rw [peak_ordered q a,e,peak_mass_two]

end FormalResearch.Discrete.Tight.Packed
