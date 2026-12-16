import FormalResearch.Discrete.PackedCopies

/-!
# Linear-size dense witnesses with all leaf pairs

The number of phase coordinates is a multiple of r−1. It is fixed
before the length, together with the ID multiplier and density floor.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable {c : ℝ}

theorem dense (hr : 3 ≤ r) (hc : 0 ≤ c) (h : c < ((r:ℝ)-2)*clockExcess) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ K : ℕ, 0 < K ∧
      ∀ l : ℕ, 2 ≤ l → DenseHit r l (K*l) c p₀ := by
  let s := r-1
  have sp : 1 ≤ s := by unfold s; omega
  have u : c < ((r-2:ℕ):ℝ)*clockExcess := by
    rw [Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat]; exact h
  obtain ⟨q,⟨t,eq⟩,hq⟩ := dense_multiple r s sp u
  subst q
  obtain ⟨M,pm,mm,cost⟩ := dense_cost r (r-2) (s*t)
  have P := tax_pos r
  refine ⟨tax r/9^(s*t)/4,by positivity,M*9^(s*t),by positivity,?_⟩
  intro l hl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hl
  let : NeZero (M*(m+2)) := ⟨by positivity⟩
  let J := ZMod (M*(m+2))
  have card : Fintype.card J = M*(m+2) := ZMod.card _
  let f : LayoutOf (r-3) s := layoutOf (by unfold s; omega)
  rw [Nat.mul_right_comm,← card]
  obtain ⟨p,hp⟩ := tune m
  have gain := packed_gain f (r:=r) (by unfold s; omega) t J hp
  exact gain_witness (by omega) hc gain ((Nat.mul_le_mul_right _ mm).trans_eq card.symm)
    (cost _ J card.symm.le) hq

theorem matching_order (hr : 3 ≤ r) (hc : 0 ≤ c) (h : c < ((r:ℝ)-2)*clockExcess) :
    ∃ p₀ A : ℝ, 0 < p₀ ∧ 0 < A ∧ ∃ K : ℕ, 0 < K ∧
      ∀ l : ℕ, 2 ≤ l →
        DenseHit r l (K*l) c p₀ ∧
        ∀ N : ℕ, DenseHit r l N c p₀ → (l:ℝ) ≤ A*N := by
  obtain ⟨p,pp,K,pk,b⟩ := dense hr hc h
  exact ⟨p,2+((r:ℝ)+1)*2^r*|log p|,pp,by positivity,K,pk,
    fun l hl => ⟨b l hl,fun _ => dense_necessary hr hc pp hl⟩⟩

end FormalResearch.Discrete.Tight.Packed
