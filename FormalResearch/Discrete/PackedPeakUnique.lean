import FormalResearch.Discrete.PackedPeakWidths

/-!
# The two reduced coefficients are intrinsic
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6) {T : K →+ Trice} {A B C D : K} {f g : K → Trice}

theorem peak_vanish (q : Fintype.card K=729) (p : PeakReader T) (d : B^27=B)
    (w : ∀ z, peakForm T A B z=0) : A=0 ∧ B=0 := by
  have u (z : K) : peakLinear A B z=0 := peak_radical q p d (mem_filter.mpr
    ⟨mem_univ _,by intros;rw [w,w,w,zero_add]⟩)
  obtain ⟨i,r⟩ := six_root (K:=K) (by rw [q];decide)
  have n : i≠0 := by intro a;simp [a] at r
  have a := u 1
  have b := u i
  simp only [peakLinear,one_pow,mul_one] at a
  have g := peak_i r
  rw [peakLinear,g.2.1,g.2.2.1,show i^81=i by
    rw [show 81=9*9 by decide,pow_mul,g.2.1,g.2.1]] at b
  have y : A+B+A^81=0 := by
    apply mul_right_cancel₀ n
    rw [zero_mul]
    linear_combination b
  have v : B=0 := peak_opposite (by linear_combination y-a)
  refine ⟨peak_no_minus q ?_,v⟩
  rw [v,sub_zero] at a
  exact eq_neg_of_add_eq_zero_right a

include β in
theorem peak_unique (r : PeakReader T) (u : PeakRep T f A B) (v : PeakRep T g C D)
    (h : ∀ x : SixReturns K, (∑ j, f (x.val j))=∑ j, g (x.val j)) : A=C ∧ B=D := by
  have q : Fintype.card K=729 := orbit_field_size β
  obtain ⟨x⟩ := six_exists (s:=3) β (by decide)
  obtain ⟨z,n,e,b,w⟩ := peak_uniform q x
  have a : e≠0 := by rcases b with rfl|rfl <;> simp
  have d : (B-D)^27=B-D := by
    rw [show (B-D)^27=B^27-D^27 from sub_pow_char_pow (p:=3) _ _ 3,u.1,v.1]
  have m : ∀ y, peakForm T (A-C) (B-D) y=0 := by
    intro y
    by_cases j : y=0
    · simp [peakForm,j]
    have t := h (stripScale (l:=2) (div_ne_zero j n) x)
    change stripSamples x.val f (y/z)=stripSamples x.val g (y/z) at t
    rw [w _ _ _ _ u,w _ _ _ _ v,div_mul_cancel₀ _ n] at t
    have s := mul_left_cancel₀ a t
    rw [peakForm,sub_mul,sub_mul,sub_add_sub_comm,map_sub]
    exact sub_eq_zero.mpr s
  obtain ⟨s,t⟩ := peak_vanish q r d m
  exact ⟨sub_eq_zero.mp s,sub_eq_zero.mp t⟩

end FormalResearch.Discrete.Tight.Packed
