import FormalResearch.Discrete.PackedTraceGrade

/-!
# Exact semiprimitive thresholds and quadratic attainment
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K]
  {k s t b l j : ℕ} (β : K ≃ₗ[Trice] Signal k)

theorem trace_power (σ : K →ₗ[Trice] Signal t) (j : ℕ) (i : Fin t) :
    Grade 2 (fun x => σ (x^(3^j+1)) i) := by
  have a : Grade 1 (fun x : K => x) := grade_linear (by intros; rfl)
  have r : Grade 1 (fun x : K => x^(3^j)) :=
    grade_linear (fun x y => add_pow_char_pow x y 3 j)
  simp only [pow_succ _ (3^j)]
  exact grade_push (grade_mul r a) (fun y => σ y i) (by intro x y; rw [map_sub];rfl)

include β in
theorem trace_linear_bound (σ : K →ₗ[Trice] Signal t)
    (d : b ∣ 3^j+1) (h : ∀ x : K, x≠0 → σ (x^b)≠0) :
    k ≤ 2*t := by
  obtain ⟨m,r⟩ := d
  have u : ∀ x : K, x ≠ 0 → (∀ i, σ (x^(3^j+1)) i=0) → False := by
    intro x hx z
    have f : σ (x^(3^j+1))=0 := funext z
    rw [r,mul_comm b m,pow_mul] at f
    exact h (x^m) (pow_ne_zero _ hx) f
  have v := grade_no_kernel β (fun x => σ (x^(3^j+1))) (fun _ => 2)
    (trace_power σ j) (by simp) u
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm t 2] using v

variable [Fintype K]

theorem trace_orbit (β : K ≃ₗ[Trice] Signal (2*s)) (hl : Odd l) (hs : 1 ≤ s)
    (v : 3*l-1 ∣ 3^(2*s)-1) (d : 3*l-1 ∣ 3^j+1) :
    (∃ σ : K →ₗ[Trice] Signal s, OrbitSafe β σ l) ∧
    ∀ t, ∀ σ : K →ₗ[Trice] Signal t, OrbitSafe β σ l → s ≤ t := by
  obtain ⟨σ,h⟩ := (orbit_common hs β).1
  refine ⟨⟨σ,h l hl⟩,?_⟩
  intro t τ z
  have a : 1 ≤ l := by obtain ⟨i,b⟩ := hl;omega
  have f := trace_linear_bound β τ d
    (orbit_exclude β τ (b:=3*l-1) (by omega) (by rw [orbit_field_size β];exact v) z)
  omega

theorem twice_common (β : K ≃ₗ[Trice] Signal (2*s)) (hs : 1 ≤ s) :
    ∃ σ : K →ₗ[Trice] Signal s, ∀ l, 1 ≤ l →
      SideSafe β l (fun x => σ (x^(2*(3*l-1)))) := by
  let F := GaloisField 3 s
  let : Fintype F := Fintype.ofFinite _
  have m : Module.finrank Trice F = s := GaloisField.finrank 3 (by omega)
  have c := orbit_field_size β
  have d : Module.finrank Trice K = 2*s := by
    have p := FiniteField.pow_finrank_eq_card 3 K
    rw [c] at p
    exact Nat.pow_right_injective (by decide : 2 ≤ 3) p
  have y : Fintype.card F = 3^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 _ (by omega)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=Trice) (K:=F) (L:=K)
    (by rw [m,d]; exact dvd_mul_left _ _)
  have z : Fintype.card K = Fintype.card F ^ 2 := by rw [y,c,mul_comm 2 s,pow_mul]
  obtain ⟨_,σ,v⟩ := odd_projection f (by rw [y]; exact (show Odd 3 by decide).pow) z m d
  refine ⟨σ,?_⟩
  intro l hl x w i
  have a := twice_return β σ (Fintype.card_fin (3*l)) hl v x w
  rw [card_image_of_injective _ i,card_univ,Fintype.card_fin] at a
  omega

theorem trace_natural (β : K ≃ₗ[Trice] Signal (2*s)) (d : 2*(3*l-1)=3^j+1)
    (a : 1 ≤ l) (hs : 1 ≤ s) (v : 3*l-1 ∣ 3^(2*s)-1) :
    (∃ f : K → Signal s, SideSafe β l f ∧ ∀ i, Grade 2 (fun x => f x i)) ∧
    (∀ t, ∀ f : K → Signal t, SideSafe β l f →
      (∀ i, Grade 2 (fun x => f x i)) → s ≤ t) ∧
    (Odd l → ∀ t, ∀ f : K → Signal t, SideSafe β l f →
      (∀ i, Grade 3 (fun x => f x i)) → s ≤ t) := by
  obtain ⟨σ,h⟩ := twice_common β hs
  have v' : 3*l-1 ∣ Fintype.card K-1 := by rw [orbit_field_size β];exact v
  refine ⟨⟨_,h l a,?_⟩,?_,?_⟩
  · intro i
    rw [d]
    exact trace_power σ j i
  · intro t f e p
    have c := side_quadratic β (by omega) v' f e p
    omega
  intro z t f e p
  obtain ⟨i,b⟩ := z
  have c := side_cubic β (by omega) v' (show Even (3*l-1) from ⟨3*i+1,by omega⟩) f e p
  omega

end FormalResearch.Discrete.Tight.Packed
