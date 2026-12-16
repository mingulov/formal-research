import FormalResearch.Discrete.PackedStripSpectrum

/-!
# Counting the kernel detects surjectivity
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  [DecidableEq B] (F : A →+ B)

omit [Fintype B] in
theorem strip_kernel_fiber (x : A) : stripMass F (F x)=stripMass F 0 := by
  unfold stripMass
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun a => stripWeight (F a) (F x))]
  apply sum_congr rfl
  intro y _
  change stripWeight (F (y+x)) (F x)=_
  simp [stripWeight]

omit [Fintype B] in
theorem strip_kernel_iff (y : B) :
    stripMass F y = if ∃ x, F x=y then stripMass F 0 else 0 := by
  split
  · next h => obtain ⟨x,rfl⟩ := h;exact strip_kernel_fiber F x
  next h =>
    push Not at h
    simp [strip_mass,h]

theorem strip_onto :
    Fintype.card B * stripMass F 0 = Fintype.card A ↔ Function.Surjective F := by
  constructor
  · intro h y
    by_contra e
    have r (b : B) : stripMass F b ≤ stripMass F 0 := by
      rw [strip_kernel_iff F b]
      split <;> omega
    have u : 0 < stripMass F 0 := by
      rw [strip_mass]
      exact card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,map_zero _⟩⟩
    have v : stripMass F y<stripMass F 0 := by rw [strip_kernel_iff F y,if_neg e];exact u
    have g := sum_lt_sum (s:=univ) (fun b _ => r b) ⟨y,mem_univ _,v⟩
    rw [strip_all_mass,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,h] at g
    exact g.false
  intro h
  have t (b) : stripMass F 0=stripMass F b := by rw [strip_kernel_iff F b,if_pos (h b)]
  have v := sum_congr (s₁:=univ) rfl (fun b _ => t b)
  rw [strip_all_mass,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at v
  exact v

end FormalResearch.Discrete.Tight.Packed
