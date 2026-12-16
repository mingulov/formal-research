import FormalResearch.Discrete.PackedNormAggregate

/-!
# Rotating pairs of exponents around the Frobenius cycle
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype ι] {i j s l : ℕ}
  (x : ι → K)

omit [CharP K 3] in
theorem norm_small (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s) (v : i<s) :
    3^i+1 < 3*l-1 := by
  have w := Nat.pow_le_pow_right (by decide : 0<3) v
  rw [pow_succ] at w
  have u := Nat.pow_le_pow_right (by decide : 0<3) e
  norm_num at u
  omega

theorem norm_gap (a : i≤j) :
    (∑ z, x z^(3^i)*x z^(3^j)) = (∑ z, x z^(3^(j-i)+1))^(3^i) := by
  rw [sum_pow_char_pow 3 i]
  apply sum_congr rfl
  intro z _
  rw [pow_succ _ (3^(j-i)),mul_pow,← pow_mul,← pow_add 3 (j-i) i,Nat.sub_add_cancel a,mul_comm]

variable [Fintype K]

omit [Fintype K] in
theorem norm_gap_zero (c : Fintype.card ι=3*l) (w : Moments x)
    (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s) (a : i≤j) (v : j-i<s) :
    ∑ z, x z^(3^i)*x z^(3^j)=0 := by
  have upper : 3^(j-i)+1+2 ≤ 3*l := by
    exact (show ∀ a b : ℕ, a<b-1 → a+2≤b by omega) _ _ (norm_small h e v)
  rw [norm_gap x a,w (3^(j-i)+1) (by rw [c];exact upper),zero_pow (by positivity)]

theorem norm_ordered (c : Fintype.card ι=3*l) (w : Moments x)
    (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s) (r : Fintype.card K=3^(2*s))
    (a : i≤j) (d : j<2*s) :
    (∑ z, x z^(3^i)*x z^(3^j)) =
      if j=i+s then (∑ z, x z^(3^s+1))^(3^i) else 0 := by
  split_ifs with p
  · rw [norm_gap x a,show j-i=s by omega]
  by_cases t : j-i<s
  · exact norm_gap_zero x c w h e a t
  have y : ∀ z, x z^(3^(2*s+i))=x z^(3^i) := by
    intro z
    rw [pow_add,pow_mul,← r,FiniteField.pow_card]
  have b := norm_gap_zero x c w h e (i:=j) (j:=2*s+i) (by omega) (by omega)
  simp only [y] at b
  simpa only [mul_comm] using b

def normEntry (s i j : ℕ) (N : K) :=
  if max i j=min i j+s then N^(3^(min i j)) else 0

theorem norm_covariance (c : Fintype.card ι=3*l) (w : Moments x)
    (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s) (r : Fintype.card K=3^(2*s))
    (i j : Fin (2*s)) :
    (∑ z, x z^(3^i.val)*x z^(3^j.val)) =
      normEntry s i.val j.val (∑ z, x z^(3^s+1)) := by
  rcases le_total i.val j.val with a|a
  · rw [normEntry,max_eq_right a,min_eq_left a]
    exact norm_ordered x c w h e r a j.isLt
  rw [normEntry,max_eq_left a,min_eq_right a]
  simpa only [mul_comm] using norm_ordered x c w h e r a i.isLt

end FormalResearch.Discrete.Tight.Packed
