import FormalResearch.Discrete.PackedArcRecurrences

/-!
# The special six-return has the certified power sums
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {i t : K}

theorem arc_roots (h : t^3=t+1) :
    (t^4)^3=1+t^4+(t+t^3) ∧ (t^4)^9=1+t^4-(t+t^3) ∧ (t^4)^3+(t^4)^2=1 := by
  have g := (peak_t h).1
  have v : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  have a : t^4=t*(t+1) := by rw [pow_succ',h]
  have b : (t^4)^3=(t-1)*(t+1) := by
    rw [← pow_mul,show 4*3=9+3 by decide,pow_add,g,h]
  have c : (t^4)^9=(t-1)*t := by
    rw [pow_right_comm,g,pow_succ',sub_pow_char (p:=3),h,one_pow,add_sub_cancel_right]
  rw [b,c,a,h]
  refine ⟨?_,by ring,?_⟩
  · linear_combination -(t+1)*v
  rw [show (t*(t+1))^2=t^4+2*t^3+t^2 by ring,a,h]
  linear_combination t^2*v + t*v

omit [CharP K 3] in
theorem arc_cubic {u : K} (e : u^3+u^2=1) (n : ℕ)
    (p : (u^3+u^2)^n=(u^3)^n+(u^2)^n) : (u^n)^3+(u^n)^2=1 := by
  rw [pow_right_comm u n 3,pow_right_comm u n 2,← p,e,one_pow]

theorem arc_frame (h : t^3=t+1) (i : K) (n : ℕ) :
    (∑ j, (sixSeed i t j)^n) =
      1+((t^4)^n+((t^4)^3)^n+((t^4)^9)^n)+((-i)^n+i^n) := by
  obtain ⟨a,b,_⟩ := arc_roots h
  rw [sixSeed,six_sum,one_pow,← a,← b,show i*(t-t^3)= -i by rw [h];ring,neg_neg]
  ring

theorem arc_moment (h : t^3=t+1) (p : i^2= -1) (n : ℕ) :
    (∑ j, (sixSeed i t j)^n)=(arcMoment n:K) := by
  have a := (arc_roots h).2.2
  have b := arc_cubic a 3 (add_pow_char _ _ 3)
  have c := arc_cubic a 9 (add_pow_char_pow _ _ 3 2)
  have d := six_seed p t 1 (by decide)
  have e := six_seed p t 2 (by decide)
  rw [arc_frame h,pow_one,pow_one,pow_one,pow_one,pow_one,neg_add_cancel,add_zero] at d
  rw [arc_frame h,neg_sq,p,plane_double,neg_neg] at e
  have w : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  have y := arc_triple_pow a b c (eq_neg_of_add_eq_zero_right d)
    (by linear_combination e - w) n
  rw [arc_frame h,y,arc_pair_pow p,arcMoment,← CharP.cast_eq_mod K 3,
    Nat.cast_add,Nat.cast_add,Nat.cast_one]

theorem arc_seed (h : t^3=t+1) (p : i^2= -1) : Function.Injective (sixSeed i t) := by
  have v : t^9≠t := by rw [(peak_t h).1];simp
  intro a b e
  apply (six_distinct p t 0 1).mpr ⟨one_ne_zero,v⟩
  rw [sixChart,sixChart,e]

end FormalResearch.Discrete.Tight.Packed
