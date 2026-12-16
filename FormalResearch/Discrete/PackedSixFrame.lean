import FormalResearch.Discrete.PackedTowerExamples

/-!
# A split frame for six-point prefix returns
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3]

/-- Last two entries centred at zero; split coordinates require i²=−1. -/
def sixFrame (i A B C D : K) : Fin 6 → K :=
  ![A,B,A+B+(C+D),A+B-(C+D),i*(C-D),-(i*(C-D))]

omit [CharP K 3] in
theorem six_sum (i A B C D : K) (j : ℕ) :
    ∑ a, sixFrame i A B C D a ^ j = A^j + B^j +
      (A+B+(C+D))^j + (A+B-(C+D))^j + (i*(C-D))^j + (-(i*(C-D)))^j := by
  simp [sixFrame,Fin.sum_univ_succ,add_assoc]

theorem six_quadratic {i : K} (h : i^2= -1) (A B C D : K) :
    ∑ a, sixFrame i A B C D a ^ 2 = A*B-C*D := by
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [six_sum,neg_sq,mul_pow i,h]
  calc
    _ = A*B-C*D + 3*(A^2+A*B+B^2+3*C*D) := by ring
    _ = _ := by rw [c,zero_mul,add_zero]

theorem six_pair (a b : K) : (a+b)^4+(a-b)^4=2*a^4+2*b^4 := by
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  calc
    _ = 2*a^4+2*b^4+3*(4*a^2*b^2) := by ring
    _ = _ := by rw [c,zero_mul,add_zero]

theorem six_quartic {i : K} (h : i^2= -1) (A B C D : K) :
    ∑ a, sixFrame i A B C D a ^ 4 = C^4+D^4-(A^3*B+A*B^3) := by
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have u : i^4=1 := by rw [show 4=2*2 by decide,pow_mul,h];norm_num
  rw [six_sum,add_assoc (A^4+B^4),six_pair,show (-(i*(C-D)))^4=(i*(C-D))^4 by ring,
      mul_pow i,u]
  calc
    _ = C^4+D^4-(A^3*B+A*B^3) +
        3*(A^4+3*A^3*B+4*A^2*B^2+3*A*B^3+B^4+C^4+8*C^2*D^2+D^4) := by ring
    _ = _ := by rw [c,zero_mul,add_zero]

theorem six_equations {i : K} (h : i^2= -1) (A B C D : K) :
    Moments (sixFrame i A B C D) ↔ A*B=C*D ∧ C^4+D^4=A^3*B+A*B^3 := by
  constructor
  · intro m
    constructor
    · exact sub_eq_zero.mp ((six_quadratic h A B C D).symm.trans (m 2 (by decide)))
    exact sub_eq_zero.mp ((six_quartic h A B C D).symm.trans (m 4 (by decide)))
  rintro ⟨p,q⟩ j e
  have c : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have r : ∑ a, sixFrame i A B C D a ^ 1 = 0 := by
    rw [six_sum]
    calc
      _ = 3*(A+B) := by ring
      _ = 0 := by rw [c,zero_mul]
  rw [Fintype.card_fin] at e
  have v : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl
  · rw [six_sum]
    calc
      _ = (3:K)*2 := by ring
      _ = 0 := by rw [c,zero_mul]
  · exact r
  · rw [six_quadratic h,p,sub_self]
  · simp only [pow_one] at r
    rw [← sum_pow_char,r,zero_pow (by decide)]
  · rw [six_quartic h,q,sub_self]

end FormalResearch.Discrete.Tight.Packed
