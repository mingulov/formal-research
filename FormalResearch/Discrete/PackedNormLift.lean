import FormalResearch.Discrete.PackedNormRead

/-!
# Linear lifts of all Frobenius pair-products
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s l m i j : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem norm_lift_near (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (r : i≤j) (t : j-i≤s) :
    ∃ A : normGraph K s l →+ K, ∀ x, A (normPoint β l x)=x^(3^i)*x^(3^j) := by
  obtain ⟨A,p⟩ := norm_lift_power β h e t
  let U : K →+ K := ⟨⟨fun x => x^(3^i),zero_pow (by positivity)⟩,
    fun x y => add_pow_char_pow x y 3 i⟩
  refine ⟨U.comp A,?_⟩
  intro x
  change (A (normPoint β l x))^(3^i) = _
  rw [p,pow_succ _ (3^(j-i)),mul_pow,← pow_mul,← pow_add 3 (j-i) i,
    Nat.sub_add_cancel r,mul_comm]

theorem norm_lift_pair (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (i j : Fin (2*s)) :
    ∃ A : normGraph K s l →+ K, ∀ x,
      A (normPoint β l x)=x^(3^i.val)*x^(3^j.val) := by
  have q : ∀ i j : Fin (2*s), i≤j → ∃ A : normGraph K s l →+ K, ∀ x,
      A (normPoint β l x)=x^(3^i.val)*x^(3^j.val) := by
    intro i j v
    have w : i.val ≤ j.val := v
    by_cases r : j.val-i.val≤s
    · exact norm_lift_near β h e w r
    obtain ⟨A,p⟩ := norm_lift_near β h e (i:=j.val) (j:=2*s+i.val)
      (by omega) (by omega)
    refine ⟨A,?_⟩
    intro x
    rw [p,pow_add 3 (2*s),pow_mul,← orbit_field_size β,FiniteField.pow_card,mul_comm]
  rcases le_total i j with v|v
  · exact q i j v
  obtain ⟨A,p⟩ := q j i v
  exact ⟨A,fun x => (p x).trans (mul_comm _ _)⟩

omit [CharP K 3] [Fintype K] in
include β in
theorem norm_prime_section :
    ∃ A : K →+ Trice, ∀ x : Trice, A (algebraMap Trice K x)=x := by
  have v : β 1 ≠ 0 := (map_ne_zero_iff _ β.injective).mpr one_ne_zero
  obtain ⟨i,p⟩ := Function.ne_iff.mp v
  let d := β 1 i
  let A : K →+ Trice := ⟨⟨fun x => β x i / d,by simp⟩,
    fun x y => by simp [add_div]⟩
  refine ⟨A,?_⟩
  intro x
  change β (algebraMap Trice K x) i / d = x
  rw [Algebra.algebraMap_eq_smul_one,map_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_div_cancel_right₀ _ p

end FormalResearch.Discrete.Tight.Packed
