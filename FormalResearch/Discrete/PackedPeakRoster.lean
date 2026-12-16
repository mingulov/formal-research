import FormalResearch.Discrete.PackedPeakUnique

/-!
# Counting distinct vectors of all six-return aggregates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev PeakCoefficients (K : Type) [Field K] [CharP K 3] := ↥(normFixed K 3) × K

abbrev PeakProfiles (K : Type) [Field K] :=
  {g : SixReturns K → Trice // ∃ f : K → Trice, Grade 2 f ∧
    ∀ x : SixReturns K, g x=∑ i, f (x.val i)}

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6) {T : K →+ Trice}

def peakTable (T : K →+ Trice) (u : PeakCoefficients K) : PeakProfiles K :=
  ⟨fun x => ∑ i, peakForm T (-u.2) u.1.val (x.val i),_,peak_grade T (-u.2) u.1.val,fun _ => rfl⟩

def peakProfileMiss (g : PeakProfiles K) := ∑ x, if g.val x=0 then 1 else 0

include β in
theorem peak_table (p : PeakReader T) : Function.Bijective (peakTable T) := by
  constructor
  · intro x y h
    have e := peak_unique β p (peak_rep T x.2 (show x.1.val^27=x.1.val from x.1.property))
      (peak_rep T y.2 (show y.1.val^27=y.1.val from y.1.property))
      (fun z => congrFun (congrArg Subtype.val h) z)
    exact Prod.ext (Subtype.ext e.2) e.1
  rintro ⟨g,f,d,h⟩
  obtain ⟨A,B,y⟩ := peak_reduce β p d
  refine ⟨(⟨B,y.1⟩,A),Subtype.ext ?_⟩
  funext x
  change (∑ j, peakForm T (-A) B (x.val j))=g x
  rw [h,y.2 _ x.property.1,(peak_rep T A y.1).2 _ x.property.1]

include β in
theorem peak_table_optimum (p : PeakReader T) (x : PeakCoefficients K) :
    728*peakProfileMiss (peakTable T x)=Fintype.card (SixReturns K)*188 ↔
      x.2^28=x.1.val^10 ∧ x.1.val≠0 := by
  have q : Fintype.card K=729 := orbit_field_size β
  have d : x.1.val^27=x.1.val := x.1.property
  have w := peak_cost_one q (peak_rep T x.2 d)
  have t : 0<Fintype.card (SixReturns K) :=
    Fintype.card_pos_iff.mpr (six_exists (s:=3) β (by decide))
  change 728*defectTotal (peakForm T (-x.2) x.1.val)=_ ↔ _
  rcases peak_scalar_gap q p x.2 d with ⟨a,b⟩|⟨a,b⟩
  · rw [a] at w
    exact ⟨fun _ => b,fun _ => by omega⟩
  have y := Nat.mul_le_mul_left (Fintype.card (SixReturns K)) a
  exact ⟨fun _ => by omega,fun h => (b h).elim⟩

end FormalResearch.Discrete.Tight.Packed
