import FormalResearch.Discrete.PackedPeakOrbit

/-!
# An intrinsic equation for the signed orbit
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] {A B : K}

omit [CharP K 3] [Fintype K] in
theorem peak_norm_condition (p : PeakOptimal A B) : A^28=B^10 ∧ B≠0 := by
  obtain ⟨c,n,h⟩ := p
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by ring,neg_ne_zero.mpr (pow_ne_zero _ n)⟩
  exact ⟨by ring,pow_ne_zero _ n⟩

omit [CharP K 3] [Fintype K] in
theorem peak_parameter (m : A^28=B^10) (n : B≠0) :
    let d := -(A^3)/B
    (d^5=A ∧ d^14= -B) ∨ (d^5= -A ∧ d^14=B) := by
  have y : (A^14)^2=(B^5)^2 := by rw [← pow_mul,← pow_mul];exact m
  let d := -(A^3)/B
  have a : d^5*B^5= -(A*A^14) := by
    rw [← mul_pow,show d*B= -(A^3) from div_mul_cancel₀ _ n]
    ring
  have b : d^14*B^14=A^14*B^10 := by
    rw [← mul_pow,show d*B= -(A^3) from div_mul_cancel₀ _ n,← m]
    ring
  change (d^5=A ∧ d^14= -B) ∨ (d^5= -A ∧ d^14=B)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with e|e
  · rw [e] at a b
    right
    exact ⟨mul_right_cancel₀ (pow_ne_zero 5 n) (by rw [a,neg_mul]),
      mul_right_cancel₀ (pow_ne_zero 14 n) (by rw [b];ring)⟩
  rw [e] at a b
  left
  exact ⟨mul_right_cancel₀ (pow_ne_zero 5 n) (by rw [a];ring),
    mul_right_cancel₀ (pow_ne_zero 14 n) (by rw [b];ring)⟩

theorem peak_norm_iff (q : Fintype.card K=729) (v : B^27=B) :
    PeakOptimal A B ↔ A^28=B^10 ∧ B≠0 := by
  refine ⟨peak_norm_condition,?_⟩
  rintro ⟨p,n⟩
  let d := -(A^3)/B
  have y : (d^5=A ∧ d^14= -B) ∨ (d^5= -A ∧ d^14=B) := peak_parameter p n
  have a : B^26=1 := mul_right_cancel₀ n (by rw [← pow_succ,v,one_mul])
  have b : d^364=1 := by
    rw [show 364=14*26 by decide,pow_mul]
    rcases y with h|h
    · rw [h.2,show (-B)^26=B^26 by ring,a]
    rw [h.2,a]
  have m : d≠0 := by intro t;simp [t] at b
  have h : ringChar K≠2 := by rw [ringChar.eq K 3];decide
  obtain ⟨c,z⟩ := (FiniteField.isSquare_iff h m).mpr (by rw [q];exact b)
  have u : c≠0 := by intro w;apply m;rw [z,w,zero_mul]
  refine ⟨c,u,?_⟩
  rw [← sq] at z
  rw [z,← pow_mul,← pow_mul] at y
  rcases y with y|y
  · exact Or.inl ⟨y.1.symm,(neg_eq_iff_eq_neg.mp y.2.symm)⟩
  exact Or.inr ⟨neg_eq_iff_eq_neg.mp y.1.symm,y.2.symm⟩

end FormalResearch.Discrete.Tight.Packed
