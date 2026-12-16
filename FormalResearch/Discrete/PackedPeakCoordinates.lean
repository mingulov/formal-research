import FormalResearch.Discrete.PackedPeakBasis

/-!
# A bijective parametrization of the full field
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] {i t : K}

theorem peak_insert (h : t^3=t+1) : Function.Injective (peakBase t) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ w
  have k := (algebraMap Trice K).injective
  have g : c=f := k (neg_injective (((peak_base h (a,b,c)).2.symm.trans
    (congrArg peakTr w)).trans (peak_base h (d,e,f)).2))
  subst f
  let A := algebraMap Trice K
  have p : A a+A b*t=A d+A e*t := add_right_cancel w
  have r : A a+A b*(t+1)=A d+A e*(t+1) := by
    have z := congrArg (fun x : K => x^3) p
    simpa only [add_pow_char _ _ 3,mul_pow,h,← map_pow,ZMod.pow_card] using z
  have j : b=e := by
    apply k
    change A b=A e
    rw [mul_add,mul_one,← add_assoc,mul_add,mul_one,← add_assoc,p] at r
    exact add_left_cancel r
  subst e
  exact congrArg (fun z => (z,b,c)) (k (add_right_cancel p))

theorem peak_split (h : t^3=t+1) (p : i^2= -1) (u : PeakSpace) :
    (peakSpace t i u)^27=peakBase t u.1-i*peakBase t u.2 := by
  simp only [peakSpace,show ∀ a b : K, (a+b)^27=a^27+b^27 from
    fun a b => add_pow_char_pow a b 3 3,mul_pow,(peak_base h _).1,(peak_i p).2.2.1,
    neg_mul,sub_eq_add_neg]

theorem peak_bijective [Fintype K] (q : Fintype.card K=729) (h : t^3=t+1)
    (p : i^2= -1) : Function.Bijective (peakSpace t i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [PeakSpace,PeakTriple,Fintype.card_prod,
    show Fintype.card Trice=3 from ZMod.card _,q]⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ u
  have w := congrArg (fun x : K => x^27) u
  simp only [peak_split h p] at w
  change peakBase t a+i*peakBase t b=peakBase t c+i*peakBase t d at u
  have z : peakBase t a+peakBase t a=peakBase t c+peakBase t c := by
    calc
      _ = (peakBase t a+i*peakBase t b)+(peakBase t a-i*peakBase t b) := by ring
      _ = _ := by rw [u,w];ring
  rw [plane_double,plane_double,neg_inj] at z
  rw [z] at u
  have y : i≠0 := by intro v;simp [v] at p
  exact Prod.ext (peak_insert h z) (peak_insert h (mul_left_cancel₀ y (add_left_cancel u)))

theorem peak_nonzero {T : K →+ Trice} (r : PeakReader T) (h : t^3=t+1) :
    ∃ y, T y≠0 := by
  let y := peakBase t (0,0,1)
  refine ⟨y,?_⟩
  intro e
  have u := r y
  have w : peakTr y= -1 := by simpa only [map_one] using (peak_base h (0,0,1)).2
  rw [e,map_zero,peakAbs,show y^27=y from (peak_base h _).1,peak_tr_add,w,plane_double,
    neg_neg] at u
  exact zero_ne_one u

end FormalResearch.Discrete.Tight.Packed
