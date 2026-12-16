import FormalResearch.Discrete.PackedPeakCount

/-!
# The missing twenty-eighth moment in the six-return chart
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {i : K}

theorem peak_pair_sum (a b : K) :
    (a+b)^28+(a-b)^28= -(a^28+b^28) := by
  rw [pow_succ (a+b) 27,pow_succ (a-b) 27,
    show (a+b)^27=a^27+b^27 from add_pow_char_pow _ _ 3 3,
    show (a-b)^27=a^27-b^27 from sub_pow_char_pow (p:=3) a b 3]
  rw [← plane_double (a^28+b^28)]
  ring

theorem peak_frame (p : i^2= -1) (a b c d : K) :
    (∑ j, sixFrame i a b c d j^28)=c^28+d^28-(a^27*b+a*b^27) := by
  rw [six_sum,add_assoc (a^28+b^28),peak_pair_sum,
    add_assoc,show (-(i*(c-d)))^28=(i*(c-d))^28 by ring,plane_double,mul_pow i,
    (peak_i p).2.2.2.2,one_mul]
  have v := peak_pair_sum c d
  rw [pow_succ (a+b) 27,show (a+b)^27=a^27+b^27 from add_pow_char_pow _ _ 3 3]
  linear_combination -v

theorem peak_seed [Fintype K] (q : Fintype.card K=729) (p : i^2= -1) (t : K) :
    (∑ j, sixSeed i t j^28)=(t^9-t)^84 := by
  have e : (t^9-t)^81=t-t^81 := by
    rw [show (t^9-t)^81=(t^9)^81-t^81 from sub_pow_char_pow (p:=3) _ _ 4,← pow_mul,
      show 9*81=Fintype.card K from q.symm,FiniteField.pow_card]
  rw [sixSeed,peak_frame p,show 84=81+3 by decide,pow_add,e,sub_pow_char (p:=3)]
  ring

theorem peak_translate (x : Fin 6 → K) (h : ∑ j, x j=0) (a : K) :
    (∑ j, (x j+a)^28)=∑ j, x j^28 := by
  have p (b : K) : (b+a)^28=b^28+b^27*a+a^27*b+a^28 := by
    rw [pow_succ (b+a) 27,show (b+a)^27=b^27+a^27 from add_pow_char_pow _ _ 3 3]
    ring
  have z : (6:K)=0 := by
    have d : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
    rw [show (6:K)=3*2 by ring,d,zero_mul]
  have d : (∑ j, x j^27)=0 := by
    rw [show (27:ℕ)=3^3 by decide,← sum_pow_char_pow,h,zero_pow (by decide)]
  simp only [p,sum_add_distrib,← Finset.sum_mul,← mul_sum,h,d,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,z,mul_zero,zero_mul,add_zero]

theorem peak_chart [Fintype K] (q : Fintype.card K=729) (p : i^2= -1) (v z t : K) :
    (∑ j, sixChart v z i t j^28)=z^28*(t^9-t)^84 := by
  have m : (∑ j, z*sixSeed i t j)=0 := by
    simpa only [pow_one] using six_scale (six_seed p t) z 1 (by decide)
  rw [show (∑ j, sixChart v z i t j^28)=∑ j, (z*sixSeed i t j)^28 from
    peak_translate _ m v]
  simp only [mul_pow,← mul_sum,peak_seed q p]

end FormalResearch.Discrete.Tight.Packed
