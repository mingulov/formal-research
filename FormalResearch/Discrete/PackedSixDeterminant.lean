import FormalResearch.Discrete.PackedSixFixed

/-!
# Exact surjectivity threshold for a twisted alternating determinant
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k j : ℕ} (β : K ≃ₗ[Trice] Signal k)

theorem six_period (p : 0<k) (e : ¬k ∣ 2*j) : 2*Nat.gcd k j < k := by
  let g := Nat.gcd k j
  have a : 0 < g := Nat.gcd_pos_of_pos_left _ p
  have b : g∣j := Nat.gcd_dvd_right k j
  obtain ⟨d,u⟩ := (show g∣k from Nat.gcd_dvd_left k j)
  have v : 2<d := by
    by_contra! t
    have r : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases r with rfl|rfl|rfl
    · simp at u;omega
    · rw [mul_one] at u
      exact e ((u.symm ▸ b : k∣j).trans (dvd_mul_left j 2))
    rw [mul_comm g 2] at u
    exact e (u.symm ▸ (mul_dvd_mul_left 2 b))
  change 2*g < k
  rw [mul_comm 2 g]
  exact (Nat.mul_lt_mul_of_pos_left v a).trans_eq u.symm

include β in
theorem six_twist (e : ¬k ∣ 2*j) (w : K) :
    ∃ x t : K, x≠0 ∧ t^(3^j)-t=w*x^(3^j+1) := by
  have c := orbit_field_size β
  have r : 0<k := by
    have a := Fintype.one_lt_card (α:=K)
    by_contra! z
    rw [show k=0 by omega,pow_zero] at c
    omega
  obtain ⟨n,d,L,h⟩ := six_quotient c j
  let σ := L.comp (LinearMap.mulLeft Trice w)
  by_contra bad
  have y : ∀ x : K, x≠0 → σ (x^(3^j+1)) ≠ 0 := by
    intro x u v
    obtain ⟨t,a⟩ := (h (w*x^(3^j+1))).mp v
    exact bad ⟨x,t,u,a⟩
  exact (six_period r e).not_ge ((trace_linear_bound β σ (dvd_refl (3^j+1)) y).trans
    (Nat.mul_le_mul_left _ d))

include β in
theorem six_determinant (j : ℕ) :
    (∀ w : K, ∃ u v : K, u*v^(3^j)-u^(3^j)*v=w) ↔ ¬k ∣ 2*j := by
  constructor
  · rintro f ⟨a,p⟩
    obtain ⟨u,v,q⟩ := f 1
    have d (x : K) : (x^(3^j))^(3^j)=x := by
      rw [← pow_mul,← pow_add,← two_mul,p,pow_mul,← orbit_field_size β,FiniteField.pow_card_pow]
    have t := congrArg (fun x : K => x^(3^j)) q
    change (u*v^(3^j)-u^(3^j)*v)^(3^j)=1^(3^j) at t
    rw [sub_pow_char_pow _ _ j,mul_pow,mul_pow,d,d,one_pow] at t
    have y : (1:K)+1=0 := by
      calc
        _ = (u*v^(3^j)-u^(3^j)*v)+(u^(3^j)*v-u*v^(3^j)) := congrArg₂ (·+·) q.symm t.symm
        _ = 0 := by ring
    rw [plane_double] at y
    exact neg_ne_zero.mpr one_ne_zero y
  intro e w
  obtain ⟨x,t,p,b⟩ := six_twist β e w
  refine ⟨1/x,t/x,?_⟩
  rw [← (div_eq_iff (pow_ne_zero (3^j+1) p)).mpr b,pow_succ,div_pow,div_pow,one_pow]
  field_simp

end FormalResearch.Discrete.Tight.Packed
