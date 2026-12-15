import FormalResearch.Discrete.PackedOrbitIncidence

/-!
# Power orbits of the multiplicative group of a finite field
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {b : ℕ}

theorem orbit_generator (K : Type) [Field K] [Fintype K] :
    ∃ g : Kˣ, orderOf g = Fintype.card K - 1 := by
  obtain ⟨g,h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card] at h
  exact ⟨g,h⟩

theorem orbit_root (p : b ∣ Fintype.card K - 1) : ∃ u : Kˣ, orderOf u = b := by
  obtain ⟨g,h⟩ := orbit_generator K
  exact ⟨_,orderOf_pow_orderOf_div (x:=g) (by rw [h]; have := Fintype.one_lt_card (α:=K); omega)
    (by rw [h]; exact p)⟩

omit [Fintype K] in
theorem orbit_power_inj (u : Kˣ) :
    Set.InjOn (fun i : ℕ => (u:K)^i) ↑(range (orderOf u)) := by
  intro i hi j hj e
  apply pow_injOn_Iio_orderOf (x:=u) (mem_range.mp hi) (mem_range.mp hj)
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val] using e

theorem orbit_powers (p : b ∣ Fintype.card K - 1) (a : 1 ≤ b) :
    ∃ H : Finset K, H.Nonempty ∧ b*H.card = Fintype.card K-1 ∧
      ∀ x ∈ H, ∃ z : K, z ≠ 0 ∧ x = z^b := by
  obtain ⟨g,h⟩ := orbit_generator K
  let u := g^b
  let H := (range (orderOf u)).image (fun i : ℕ => (u:K)^i)
  have c : b*H.card = Fintype.card K-1 := by
    unfold H
    rw [card_image_of_injOn (orbit_power_inj u),card_range]
    unfold u
    rw [orderOf_pow_of_dvd (by omega) (by rw [h]; exact p),h,mul_comm,Nat.div_mul_cancel p]
  have m : H.Nonempty := by
    apply card_pos.mp
    have := Fintype.one_lt_card (α:=K)
    by_contra! j
    rw [show H.card=0 by omega,mul_zero] at c
    omega
  refine ⟨H,m,c,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine ⟨(g:K)^i,pow_ne_zero i g.ne_zero,?_⟩
  rw [show (u:K) = (g:K)^b from Units.val_pow_eq_pow_val g b,pow_right_comm]

end FormalResearch.Discrete.Tight.Packed
