import FormalResearch.Discrete.PackedBeamScalar

/-!
# Recovering a seed up to its fifth-power ambiguity
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K}

/-- A six-return has no nonidentity translational symmetries, despite
its cardinality being divisible by the characteristic. -/
theorem beam_translate (p : Moments x) (i : Function.Injective x) (d : K)
    (w : ∀ j, ∃ l, x j+d=x l) : d=0 := by
  obtain ⟨A,B,C,_,m⟩ := beam_polynomial p i
  have u (j) : 2*x j^3*d^3+d^6+A*d^3+B*d=0 := by
    obtain ⟨l,e⟩ := w j
    have r := m l
    rw [← e,show (x j+d)^6=((x j+d)^3)^2 by ring,add_pow_char _ _ 3] at r
    linear_combination r - m j
  have n : x 0-x 1≠0 := sub_ne_zero.mpr fun y => (by decide : (0:Fin 6)≠1) (i y)
  have h : (x 0-x 1)^3*d^3=0 := by
    apply beam_cancel
    rw [sub_pow_char (p:=3)]
    linear_combination u 0 - u 1
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ n))

omit [CharP K 3] in
theorem beam_stamp (p : Moments x) (v : Kˣ × K) (σ : Equiv.Perm (Fin 6)) :
    (∑ j, (beamPoint x v (σ j))^5) = ((v.1:K)^5)⁻¹ * (∑ j, x j^5) := by
  have m := odd_leading _ p (fun _ : ℕ => -v.2) (range 5) 0 (by decide)
  simp only [pow_zero,one_mul,sub_neg_eq_add,prod_const,card_range,zero_add] at m
  rw [Equiv.sum_comp σ (fun s => (beamPoint x v s)^5)]
  simp only [beamPoint,mul_pow,inv_pow,← mul_sum,m]

omit [CharP K 3] in
theorem beam_separate (i : Function.Injective x) (v : Kˣ × K) :
    Function.Injective (beamPoint x v) :=
  fun _ _ e => i (add_right_cancel (mul_left_cancel₀ (inv_ne_zero v.1.ne_zero) e))

theorem beam_same (p : Moments x) (i : Function.Injective x)
    {v w : Kˣ × K} {σ τ : Equiv.Perm (Fin 6)}
    (h : ∀ j, beamPoint x v (σ j)=beamPoint x w (τ j))
    (l : (v.1:K)^5=(w.1:K)^5 → v.1=w.1) :
    v=w ∧ σ=τ := by
  have a := beam_stamp p v σ
  simp_rw [h] at a
  rw [beam_stamp p] at a
  have b := l (inv_injective (mul_right_cancel₀ (six_nonzero_slope ⟨x,p,i⟩) a.symm))
  have q := beam_translate p i (v.2-w.2) (by
    intro j
    refine ⟨τ (σ.symm j),?_⟩
    have e := h (σ.symm j)
    rw [Equiv.apply_symm_apply,beamPoint,beamPoint,b] at e
    have r := mul_left_cancel₀ (inv_ne_zero w.1.ne_zero) e
    linear_combination r)
  have n : v=w := Prod.ext b (sub_eq_zero.mp q)
  subst w
  exact ⟨rfl,Equiv.ext fun j => beam_separate i v (h j)⟩

end FormalResearch.Discrete.Tight.Packed
