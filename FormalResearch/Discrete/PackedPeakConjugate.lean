import FormalResearch.Discrete.PackedPeakNormalize

/-!
# Two descent identities for the Frobenius involution
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {x y : K}

omit [Fintype K] in
theorem peak_opposite (e : x= -x) : x=0 := by
  have w := add_eq_zero_iff_eq_neg.mpr e
  rw [plane_double,neg_eq_zero] at w
  exact w

theorem peak_no_minus (q : Fintype.card K=729) (h : x^81= -x) : x=0 := by
  have e : ((x^81)^81)^81=x := by
    rw [← pow_mul,← pow_mul,show 81*81*81=Fintype.card K*Fintype.card K by rw [q],
      pow_mul,FiniteField.pow_card,FiniteField.pow_card]
  have w : (-x)^81= -(x^81) := by ring
  rw [h,w,h,neg_neg,h] at e
  exact peak_opposite e.symm

theorem peak_fixed (q : Fintype.card K=729) (d : y^27=y)
    (h : peakLinear x y 1=0) : x^27=x ∧ y=x+x^3 := by
  simp only [peakLinear,one_pow,mul_one] at h
  have w : x+x^81=y := by rw [← sub_eq_zero];linear_combination h
  have z := congrArg (fun t => t^27) w
  rw [show (x+x^81)^27=x^27+(x^81)^27 from add_pow_char_pow _ _ 3 3,
    pow_right_comm x 81,d] at z
  have r : x^27-x=0 := by
    apply peak_no_minus q
    rw [show (x^27-x)^81=(x^27)^81-x^81 from sub_pow_char_pow (p:=3) _ _ 4]
    linear_combination z - w
  have e := sub_eq_zero.mp r
  rw [show 81=27*3 by decide,pow_mul,e] at w
  exact ⟨e,w.symm⟩

theorem peak_lift (q : Fintype.card K=729) (e : (y^27-y^9)^27=y^27-y^9) :
    y^27=y := by
  have a : (y^3-y)^27=y^3-y := by
    apply (show Function.Injective (fun z : K => z^9) from iterateFrobenius_inj K 3 2)
    change ((y^3-y)^27)^9=(y^3-y)^9
    rw [pow_right_comm _ 27,show (y^3-y)^9=(y^3)^9-y^9 from sub_pow_char_pow (p:=3) _ _ 2,
      ← pow_mul,show 3*9=27 by decide,e]
  rw [show (y^3-y)^27=(y^3)^27-y^27 from sub_pow_char_pow (p:=3) _ _ 3,
    pow_right_comm y 3] at a
  have v : (y^27-y)^3=y^27-y := by
    rw [sub_pow_char (p:=3)];linear_combination a
  have w : (y^27-y)^27=y^27-y := by
    rw [show 27=(3*3)*3 by decide,pow_mul,pow_mul,v,v,v]
  rw [show (y^27-y)^27=(y^27)^27-y^27 from sub_pow_char_pow (p:=3) _ _ 3,peak_conj q] at w
  exact sub_eq_zero.mp (peak_opposite (w.symm.trans (neg_sub _ y).symm))

end FormalResearch.Discrete.Tight.Packed
