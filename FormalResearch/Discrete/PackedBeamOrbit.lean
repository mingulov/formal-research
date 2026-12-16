import FormalResearch.Discrete.PackedBeamLabel

/-!
# Counting orderings modulo the affine stabilizer
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev BeamIndex := Fin 30 × Equiv.Perm (Fin 6)
def BeamMany {K : Type} [Field K] (n : ℕ) (f : K → Trice) :=
  ∃ C : BeamIndex → PivotBad f × Fin n, Function.Injective C

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K] {n : ℕ}
  {x : Fin 6 → K}

/-- All 720 orderings, with at most the fifth-power ambiguity. -/
theorem beam_orbit (q : 30≤Fintype.card K) (p : Moments x) (i : Function.Injective x)
    (r : BeamLabels K n) (f : K → Trice)
    (h : ∃ v z, z≠0 ∧ ∑ j, f (z*(x j+v))=0) : BeamMany n f := by
  obtain ⟨P,d,w⟩ := beam_choose q p i f h
  obtain ⟨g,a⟩ := r
  let y (t : BeamIndex) (j : Fin 6) := beamPoint x (P t.1) (t.2 j)
  have b (t : BeamIndex) : Moments (y t) ∧ Function.Injective (y t) ∧
      ∑ j, f (y t j)=0 := by
    refine ⟨?_,(beam_separate i (P t.1)).comp t.2.injective,?_⟩
    · intro j e
      exact (Fintype.sum_equiv t.2 _ (fun s => (beamPoint x (P t.1) s)^j)
        (fun _ => rfl)).trans ((six_scale (six_shift p _) _) j e)
    exact (Fintype.sum_equiv t.2 _ (fun s => f (beamPoint x (P t.1) s))
      (fun _ => rfl)).trans (w t.1)
  let C (t : BeamIndex) : PivotBad f × Fin n := (⟨_,b t⟩,g (P t.1).1)
  refine ⟨C,?_⟩
  rintro ⟨u,σ⟩ ⟨v,τ⟩ m
  have e : y (u,σ)=y (v,τ) := congrArg (fun t : PivotBad f × Fin n => t.1.val) m
  have l : g (P u).1=g (P v).1 := congrArg Prod.snd m
  obtain ⟨j,k⟩ := beam_same p i (v:=P u) (w:=P v) (σ:=σ) (τ:=τ)
    (congrFun e) (a _ _ l)
  exact Prod.ext (d j) k

theorem beam_local (q : 30≤Fintype.card K) (p : Moments x) (i : Function.Injective x)
    (f : K → Trice) (h : ∑ j, f (x j)=0) :
    4320≤#{y : Fin 6 → K | Moments y ∧ Function.Injective y ∧ ∑ j, f (y j)=0} := by
  obtain ⟨C,d⟩ := beam_orbit q p i (beam_five K) f ⟨0,1,one_ne_zero,by simpa using h⟩
  have w := Fintype.card_le_of_injective C d
  unfold PivotBad BeamIndex at w
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_subtype,show Nat.factorial 6=720 by decide] at w
  omega

end FormalResearch.Discrete.Tight.Packed
