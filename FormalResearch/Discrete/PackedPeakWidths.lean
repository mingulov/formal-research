import FormalResearch.Discrete.PackedPeakSelector

/-!
# The complete quadratic error curve at order 729
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

def peakMinimum : ℕ → ℕ
  | 0 => 728
  | 1 => 188
  | 2 => 32
  | _+3 => 0

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6)

omit [CharP K 3] [Algebra Trice K] in
theorem peak_null (f : K → Signal 0) : stripMiss 2 f=Fintype.card (SixReturns K) := by
  have a (x : StripReturns K 2) : ∑ i, f (x.val i)=0 := Subsingleton.elim _ _
  simp only [stripMiss,stripMass,a,stripWeight,if_true,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id,mul_one]

include β in
/-- For every width, the best fraction of ordered six-returns left
undetected by quadratic side checks is exactly peakMinimum t / 728. -/
theorem peak_width (t : ℕ) :
    (∃ f : K → Signal t, (∀ j, Grade 2 (fun z => f z j)) ∧
      728*stripMiss 2 f=Fintype.card (SixReturns K)*peakMinimum t) ∧
    ∀ f : K → Signal t, (∀ j, Grade 2 (fun z => f z j)) →
      Fintype.card (SixReturns K)*peakMinimum t ≤ 728*stripMiss 2 f := by
  have q : Fintype.card K=729 := orbit_field_size β
  obtain ⟨u,h⟩ := peak_root q
  obtain ⟨i,p⟩ := six_root (K:=K) (by rw [q];decide)
  obtain ⟨T,r⟩ := peak_reader β
  obtain ⟨v,w⟩ := peak_witness q r h p
  rcases t with _|t
  · refine ⟨⟨0,fun j => Fin.elim0 j,?_⟩,?_⟩
    · rw [peak_null,peakMinimum,mul_comm]
    intro f _
    rw [peak_null,peakMinimum,mul_comm]
  rcases t with _|t
  · refine ⟨⟨fun z _ => peakSide T 1 z,fun _ => peak_side_grade _ _,?_⟩,?_⟩
    · rw [strip_scalar_miss];exact v
    intro f a
    have d : (fun z (_ : Fin 1) => f z 0)=f := by
      funext z j;rw [Subsingleton.elim j 0]
    have g := (peak_classify β r (a 0)).1
    rw [← strip_scalar_miss,d] at g
    exact g
  rcases t with _|t
  · refine ⟨⟨peakBundle (peakSide T 1) (peakSide T (peakFactor u i)),?_,w⟩,
      fun _ a => peak_two_lower β a⟩
    intro j
    fin_cases j
    · exact peak_side_grade _ _
    exact peak_side_grade _ _
  obtain ⟨f,a,b⟩ := peak_large β (show 3≤t+3 by omega)
  refine ⟨⟨f,a,?_⟩,?_⟩
  · rw [b,peakMinimum,mul_zero,mul_zero]
  intro g _
  rw [peakMinimum,mul_zero]
  exact Nat.zero_le _

end FormalResearch.Discrete.Tight.Packed
