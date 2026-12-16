import FormalResearch.Discrete.PackedSixSlope

/-!
# At order 81 the fifth moment ranges over the sixteenth roots of unity
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {b : ℕ} (β : K ≃ₗ[Trice] Signal 4)

omit [Algebra Trice K] in
theorem six_anti (c : Fintype.card K=81) (u t : K) (e : t^9-t=u) (p : u≠0) :
    u^16=1 := by
  have q : u^9= -u := by
    rw [← e,show (t^9-t)^9=(t^9)^9-t^9 from sub_pow_char_pow (p:=3) (t^9) t 2,
      ← pow_mul,show 9*9=Fintype.card K from c.symm,FiniteField.pow_card,neg_sub]
  have a : u^8= -1 := by
    apply mul_right_cancel₀ p
    rw [← pow_succ,neg_one_mul]
    exact q
  rw [show 16=8*2 by decide,pow_mul,a]
  norm_num

include β in
theorem six_eighty_one (w : K) :
    (∃ x : SixReturns K, ∑ j, x.val j ^ 5=w) ↔ w^16=1 := by
  have c : Fintype.card K=81 := orbit_field_size β
  constructor
  · rintro ⟨⟨x,m,f⟩,rfl⟩
    obtain ⟨i,h⟩ := six_root (K:=K) (by rw [c];decide)
    obtain ⟨v,z,j,t,a,g,u,rfl⟩ := six_cover h x m f
    change (∑ l, sixChart v z j t l ^ 5)^16=1
    have d : z^80=1 := by
      have r := FiniteField.pow_card_sub_one_eq_one z a
      rw [c] at r
      exact r
    rw [six_slope g,mul_pow,show (-(z^5))^16=(z^5)^16 by ring,
      ← pow_mul,show 5*16=80 by decide,d,one_mul,pow_right_comm,
      six_anti c _ t rfl (sub_ne_zero.mpr u),one_pow]
  intro u
  have p : w≠0 := by intro r;simp [r] at u
  have d : 5 ∣ Fintype.card K-1 := by rw [c];decide
  obtain ⟨z,a⟩ := orbit_root d
  let y := -(w^13)
  have e : y≠0 := neg_ne_zero.mpr (pow_ne_zero _ p)
  have r : 3*2=5+1 := rfl
  refine ⟨⟨orbitList z y 5,orbit_moments a r,orbit_injective a r e⟩,?_⟩
  change ∑ l, orbitList z y 5 l ^ 5=w
  rw [orbit_last a r]
  calc
    _ = (w^16)^4*w := by unfold y;ring
    _ = _ := by rw [u,one_pow,one_mul]

theorem six_safe_four (σ : K →ₗ[Trice] Signal b) :
    OrbitSafe β σ 2 ↔ ∀ w, w^16=1 → σ w≠0 := by
  rw [six_projection]
  constructor
  · intro h w a
    obtain ⟨x,rfl⟩ := (six_eighty_one β w).mpr a
    exact h x
  intro h x
  exact h _ ((six_eighty_one β _).mp ⟨x,rfl⟩)

end FormalResearch.Discrete.Tight.Packed
