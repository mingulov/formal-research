import FormalResearch.Discrete.PackedArcLast

/-!
# Prime-field power sums for the two Frobenius orbits
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3]

theorem arc_triple_rec (n : ℕ) :
    (arcTriple (n+3):K)+(arcTriple (n+2):K)=(arcTriple n:K) := by
  have c : ∀ m : Fin 13, (arcTriple (m.val+3)+arcTriple (m.val+2))%3 =
      arcTriple m.val%3 := by decide
  have y := c ⟨n%13,Nat.mod_lt _ (by decide)⟩
  simp only [arcTriple,Nat.mod_add_mod,Nat.mod_mod] at y
  rw [← Nat.cast_add,CharP.cast_eq_mod K 3]
  refine Eq.trans ?_ (CharP.cast_eq_mod K 3 (arcTriple n)).symm
  simp only [arcTriple,Nat.mod_add_mod,Nat.mod_mod]
  exact congrArg (fun z : ℕ => (z:K)) y

theorem arc_pair_rec (n : ℕ) :
    (arcPair (n+2):K)+(arcPair n:K)=0 := by
  have c : ∀ m : Fin 4, (arcPair (m.val+2)+arcPair m.val)%3=0 := by decide
  have y := c ⟨n%4,Nat.mod_lt _ (by decide)⟩
  simp only [arcPair,Nat.mod_add_mod,Nat.mod_mod] at y
  rw [← Nat.cast_add,CharP.cast_eq_mod K 3]
  simp only [arcPair,Nat.mod_add_mod]
  exact (congrArg (fun z : ℕ => (z:K)) y).trans Nat.cast_zero

theorem arc_pair_pow {i : K} (h : i^2= -1) (n : ℕ) :
    (-i)^n+i^n=(arcPair n:K) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [show arcPair 0=2 by decide];norm_num
    | 1 => rw [show arcPair 1=0 by decide];simp
    | n+2 =>
      rw [pow_add,pow_add,neg_sq,h,mul_neg_one,mul_neg_one,← neg_add,ih n (by omega)]
      exact (eq_neg_of_add_eq_zero_left (arc_pair_rec n)).symm

theorem arc_triple_pow {a b c : K} (a₁ : a^3+a^2=1) (a₂ : b^3+b^2=1)
    (a₃ : c^3+c^2=1) (h₁ : a+b+c= -1) (h₂ : a^2+b^2+c^2=1) (n : ℕ) :
    a^n+b^n+c^n=(arcTriple n:K) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [show arcTriple 0=0 by decide,Nat.cast_zero,pow_zero,pow_zero,pow_zero,
        plane_double,neg_add_cancel]
    | 1 =>
      rw [show arcTriple 1=2 by decide,pow_one,pow_one,pow_one,h₁,show (2:ℕ)=1+1 by rfl,
        Nat.cast_add,Nat.cast_one,plane_double]
    | 2 => rw [show arcTriple 2=1 by decide,Nat.cast_one,h₂]
    | n+3 =>
      apply add_right_cancel (b:=(arcTriple (n+2):K))
      rw [arc_triple_rec,← ih (n+2) (by omega),← ih n (by omega)]
      simp only [pow_add]
      linear_combination a^n*a₁ + b^n*a₂ + c^n*a₃

end FormalResearch.Discrete.Tight.Packed
