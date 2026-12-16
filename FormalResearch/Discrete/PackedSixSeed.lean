import FormalResearch.Discrete.PackedSixFrame

/-!
# Rational branches and the fifth power sum
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {i t z : K}

def sixSeed (i t : K) := sixFrame i 1 (t^4) t (t^3)

/-- The parametrization uses translation, scale, choice of square root and one field element. -/
def sixChart (v z i t : K) (a : Fin 6) := z*sixSeed i t a + v

theorem six_seed (h : i^2= -1) (t : K) : Moments (sixSeed i t) := by
  rw [sixSeed,six_equations h]
  constructor <;> ring

omit [CharP K 3] in
theorem six_fifth_integer (t : K) :
    1+t^20+(1+t^4+(t+t^3))^5+(1+t^4-(t+t^3))^5 =
      -(t^9-t)^2 + 3*(t^20+7*t^18+20*t^16+40*t^14+70*t^12+66*t^10+
        70*t^8+40*t^6+20*t^4+7*t^2+1) := by ring

theorem six_fifth (i t : K) : ∑ a, sixSeed i t a ^ 5 = -(t^9-t)^2 := by
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [sixSeed,six_sum,add_assoc,show ∀ u : K, u^5+(-u)^5=0 by intro;ring,
    add_zero,one_pow,← pow_mul,show 4*5=20 by decide,six_fifth_integer,c,zero_mul,add_zero]

omit [CharP K 3] in
theorem six_scale {ι : Type} [Fintype ι] {x : ι → K} (h : Moments x) (z : K) :
    Moments (fun a => z*x a) := by
  intro j e
  simp only [mul_pow,← mul_sum,h j e,mul_zero]

omit [CharP K 3] in
theorem six_shift {ι : Type} [Fintype ι] {x : ι → K} (h : Moments x) (v : K) :
    Moments (fun a => x a + v) := by
  intro j e
  have m := product_test x h (fun _ : ℕ => -v) (range j) 0 (by simpa using e)
  simpa [prod_const] using m

theorem six_chart (h : i^2= -1) (t v z : K) : Moments (sixChart v z i t) :=
  six_shift (six_scale (six_seed h t) z) v

theorem six_slope (h : i^2= -1) (t v z : K) :
    ∑ a, sixChart v z i t a ^ 5 = -(z^5)*(t^9-t)^2 := by
  have m := odd_leading _ (six_scale (six_seed h t) z)
    (fun _ : ℕ => -v) (range 5) 0 (by decide)
  simp only [pow_zero,one_mul,sub_neg_eq_add,prod_const,card_range,zero_add] at m
  unfold sixChart
  rw [m]
  simp only [mul_pow,← mul_sum,six_fifth,mul_neg,neg_mul]

theorem six_distinct (h : i^2= -1) (t v z : K) :
    Function.Injective (sixChart v z i t) ↔ z ≠ 0 ∧ t^9 ≠ t := by
  have a := six_chart h t v z
  have p : (∑ b, sixChart v z i t b ^ (Fintype.card (Fin 6)-1)) =
      -(z^5)*(t^9-t)^2 := six_slope h t v z
  constructor
  · intro f
    have q := trace_slope _ 0 f
    rw [odd_slope _ a,p] at q
    exact ⟨fun u => q (by simp [u]),fun u => q (by simp [u])⟩
  rintro ⟨u,w⟩
  exact plane_injective a (p.trans_ne
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ u)) (pow_ne_zero _ (sub_ne_zero.mpr w))))

end FormalResearch.Discrete.Tight.Packed
