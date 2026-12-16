import FormalResearch.Discrete.PackedStripTwist

/-!
# A safe base map hits every value and hits zero only at zero
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [CharP F 3] [Algebra Trice F]
  {s l : ℕ} (β : F ≃ₗ[Trice] Signal (2*s))

theorem strip_tail (h : 2*(3*l-1)=3^s+1) (p : 2≤s)
    {f : F → Signal s} (d : ∀ j, Grade 2 (fun z => f z j)) (t : SideSafe β l f)
    (x : StripReturns F l) :
    Function.Surjective (stripSamples x.val f) ∧
    (∀ a, stripSamples x.val f a=0 ↔ a=0) ∧ ∑ i, x.val i^(3^s+1)≠0 := by
  obtain ⟨B,w⟩ := norm_canonical β h p f d t
  refine ⟨?_,?_,?_⟩
  · intro b
    have q := strip_realized β h p w x b
    have a : 0<stripMass B.toAddMonoidHom b := by
      obtain ⟨y,e⟩ := B.surjective b
      rw [strip_mass]
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have j : 0<stripMass (stripSamples x.val f) b := by
      have L (R n m i : ℕ) (c : 0<m) (w : i≤1) (g : n+R*i=(R+1)*m) : 0<n := by
        have r := Nat.mul_le_mul_left (R+1) (show 1≤m from c)
        have z := Nat.mul_le_mul_left R w
        rw [mul_one] at r z
        omega
      exact L _ _ _ _ a (by unfold stripWeight;split <;> decide) q
    rw [strip_mass] at j
    obtain ⟨z,e⟩ := card_pos.mp j
    exact ⟨z,(mem_filter.mp e).2⟩
  · intro a
    constructor
    · intro y
      by_contra e
      exact (norm_safe_iff β _).mp t _ (six_scale x.property.1 a)
        (fun _ _ g => x.property.2 (mul_left_cancel₀ e g)) y
    rintro rfl
    funext j
    simp [stripSamples,Finset.sum_apply,nsmul_eq_mul,show (3:Trice)=0 by decide]
  intro r
  apply norm_distinct β h x.val x.property.1 x.property.2
  apply Subtype.ext
  exact (norm_total (s:=s) (orbit_field_size β) x.val).trans r

end FormalResearch.Discrete.Tight.Packed
