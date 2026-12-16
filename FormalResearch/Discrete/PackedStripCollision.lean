import FormalResearch.Discrete.PackedStripSix

/-!
# The exact second-moment transform
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] {t : ℕ}

theorem strip_fiber_sum (f : V → A) : ∑ y, stripMass f (f y)=∑ b, stripMass f b^2 := by
  have p (y : V) : (∑ b, stripWeight (f y) b*stripMass f b)=stripMass f (f y) := by
    simp [stripWeight]
  calc
    _ = ∑ y, ∑ b, stripWeight (f y) b*stripMass f b :=
      sum_congr rfl (fun y _ => (p y).symm)
    _ = _ := by rw [sum_comm]; simp only [← Finset.sum_mul,stripMass,sq]

theorem strip_transform (f : V → Signal t) :
    3 * (∑ c : Signal t, stripPairs (fun z => stripRead c (f z)))=
      3^t*(Fintype.card V)^2+2*3^t*(∑ b, stripMass f b^2) := by
  have m := sum_congr (s₁:=univ) rfl (fun y _ => strip_mass_total f (f y))
  rw [← mul_sum,sum_comm,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,strip_fiber_sum] at m
  have e (c : Signal t) :
      stripPairs (fun z => stripRead c (f z))=
        ∑ y, stripMass (fun z => stripRead c (f z)) (stripRead c (f y)) := by
    unfold stripPairs stripMass
    rw [sum_comm]
  simp only [e]
  rw [m];ring

end FormalResearch.Discrete.Tight.Packed
