import FormalResearch.Discrete.PackedPeakThree

/-!
# Classification in terms of original scalar six-return aggregates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6) {A B : K} {T : K →+ Trice} {f : K → Trice}

def PeakSelector (T : K →+ Trice) (f : K → Trice) : Prop :=
  ∃ c : K, c≠0 ∧ ∃ e : Trice, (e=1 ∨ e= -1) ∧
    ∀ x : SixReturns K, (∑ j, f (x.val j))=e*∑ j, peakSide T c (x.val j)

omit [CharP K 3] [Algebra Trice K] in
theorem peak_select (q : Fintype.card K=729) (d : PeakRep T f A B)
    (p : PeakOptimal A B) : PeakSelector T f := by
  obtain ⟨c,n,m⟩ := p
  have v := peak_side_rep q T c
  refine ⟨c,n,?_⟩
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨1,Or.inl rfl,fun x => by rw [one_mul,d.2 _ x.property.1,v.2 _ x.property.1]⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  intro x
  rw [neg_one_mul,d.2 _ x.property.1,v.2 _ x.property.1,← map_neg]
  congr 1
  ring

omit [Algebra Trice K] [CharP K 3] in
theorem peak_same (d : PeakSelector T f) :
    ∃ c : K, c≠0 ∧ defectTotal f=defectTotal (peakSide T c) := by
  obtain ⟨c,n,e,v,h⟩ := d
  have u : e≠0 := by rcases v with rfl|rfl <;> simp
  refine ⟨c,n,?_⟩
  simp only [defectTotal,h,mul_eq_zero,or_iff_right u]

include β in
theorem peak_classify (r : PeakReader T) (p : Grade 2 f) :
    (Fintype.card (SixReturns K)*188≤728*defectTotal f) ∧
    (728*defectTotal f=Fintype.card (SixReturns K)*188 ↔ PeakSelector T f) ∧
    (728*defectTotal f<Fintype.card (SixReturns K)*224 ↔ PeakSelector T f) := by
  have q : Fintype.card K=729 := orbit_field_size β
  have a : 0<Fintype.card (SixReturns K) := Fintype.card_pos_iff.mpr
    (six_exists (s:=3) β (by decide))
  obtain ⟨A,B,d⟩ := peak_reduce β r p
  have w := peak_cost_one q d
  have v : PeakSelector T f → 728*defectTotal f=Fintype.card (SixReturns K)*188 := by
    intro y
    obtain ⟨c,n,m⟩ := peak_same y
    have g := peak_cost_one q (peak_side_rep q T c)
    rw [peak_attained q r (show PeakOptimal (c^10) (-(c^28)) from
      ⟨c,n,Or.inl ⟨rfl,rfl⟩⟩)] at g
    omega
  rcases peak_scalar_gap q r A d.1 with ⟨u,e⟩|⟨u,_⟩
  · have b := peak_select q d ((peak_norm_iff q d.1).mpr e)
    rw [u] at w
    exact ⟨by omega,⟨fun _ => b,v⟩,⟨fun _ => b,fun _ => by omega⟩⟩
  have l := Nat.mul_le_mul_left (Fintype.card (SixReturns K)) u
  exact ⟨by omega,⟨fun e => by omega,v⟩,⟨fun e => by omega,fun e => by have := v e;omega⟩⟩

end FormalResearch.Discrete.Tight.Packed
