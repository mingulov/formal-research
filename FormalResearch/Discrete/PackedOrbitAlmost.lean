import FormalResearch.Discrete.PackedOrbitSafe

/-!
# A half-field lower bound up to a length-dependent additive term
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k t b l : ℕ} (β : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal t)

theorem orbit_kernel (e : 3*l=b+1) (p : b ∣ Fintype.card K - 1)
    (h : OrbitSafe β σ l) :
    (#{x | σ x = 0})^2 < b^2 * Fintype.card K := by
  let A := univ.filter (fun x => σ x = 0)
  have m : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,σ.map_zero⟩⟩
  obtain ⟨H,v,c,g⟩ := orbit_powers p (by omega)
  have j := orbit_incidence H A v m (by
    intro x hx y hy z hz r
    obtain ⟨w,hw,rfl⟩ := g x hx
    obtain ⟨u,hu,rfl⟩ := g y hy
    have f := (mem_filter.mp r).2
    rw [← mul_pow,map_add,(mem_filter.mp hz).2,zero_add] at f
    exact orbit_exclude β σ e p h _ (mul_ne_zero hw hu) f)
  have a : 1 < Fintype.card K := Fintype.one_lt_card
  have v : (Fintype.card K:ℝ)-1 ≤ (b:ℝ)*H.card := by
    rw [← Nat.cast_mul,c,Nat.cast_sub (by omega : 1 ≤ Fintype.card K),Nat.cast_one]
  have r : 0 < A.card := card_pos.mpr m
  have w : (A.card:ℝ) ≤ 1 ∨ 2 ≤ (A.card:ℝ) := by
    exact_mod_cast (show A.card ≤ 1 ∨ 2 ≤ A.card by omega)
  have t := orbit_root_bound (by exact_mod_cast a) (by exact_mod_cast r) w
    (by exact_mod_cast (show 1 ≤ b by omega)) v j
  exact_mod_cast t

omit [CharP K 3] in
theorem orbit_field_size (β : K ≃ₗ[Trice] Signal k) :
    Fintype.card K = 3^k := by
  rw [Fintype.card_congr β.toEquiv,Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Trice=3 from ZMod.card _]

theorem orbit_almost (e : 3*l=b+1) (p : b ∣ 3^k-1)
    (h : OrbitSafe β σ l) : 3^k < (b*3^t)^2 := by
  have a := orbit_kernel β σ e (by rw [orbit_field_size β]; exact p) h
  have m := orbit_fibers σ
  rw [orbit_field_size β] at m a
  have z := Nat.pow_le_pow_left m 2
  rw [mul_pow] at z
  have f := z.trans_lt (Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < (3^t)^2))
  rw [sq,mul_comm (b^2),mul_assoc,← mul_pow b (3^t) 2] at f
  exact Nat.lt_of_mul_lt_mul_left f

end FormalResearch.Discrete.Tight.Packed
