import FormalResearch.Discrete.PackedStripPolar

/-!
# Counting collisions through their three fibers
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

def stripWeight {A : Type} [DecidableEq A] (a b : A) := if a=b then (1:ℕ) else 0

def stripMass {V A : Type} [Fintype V] [DecidableEq A] (f : V → A) (a : A) :=
  ∑ x, stripWeight (f x) a

theorem strip_mass {V A : Type} [Fintype V] [DecidableEq A] (f : V → A) (a : A) :
    stripMass f a = #{x | f x=a} := by
  simp only [stripMass,stripWeight,sum_boole,Nat.cast_id]

variable {V : Type} [Fintype V] (f : V → Trice)

def stripPairs (f : V → Trice) := ∑ x, ∑ y, stripWeight (f x) (f y)

theorem strip_total :
    stripMass f 0+stripMass f 1+stripMass f (-1)=Fintype.card V := by
  have e : ∀ a : Trice, stripWeight a 0+stripWeight a 1+stripWeight a (-1)=1 := by
    unfold stripWeight;decide
  unfold stripMass
  rw [← sum_add_distrib,← sum_add_distrib]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]

theorem strip_collision :
    stripPairs f=stripMass f 0^2+stripMass f 1^2+stripMass f (-1)^2 := by
  have e : ∀ a b : Trice, stripWeight a b=
      stripWeight a 0*stripWeight b 0+stripWeight a 1*stripWeight b 1+
        stripWeight a (-1)*stripWeight b (-1) := by unfold stripWeight;decide
  unfold stripPairs
  calc
    _ = ∑ x, ∑ y, (stripWeight (f x) 0*stripWeight (f y) 0+
        stripWeight (f x) 1*stripWeight (f y) 1+
        stripWeight (f x) (-1)*stripWeight (f y) (-1)) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => e _ _
    _ = _ := by simp only [sum_add_distrib,← mul_sum,← Finset.sum_mul,stripMass,sq]

end FormalResearch.Discrete.Tight.Packed
