import FormalResearch.Discrete.PackedTraceOrbit

/-!
# Quadratic and cubic budget obstructions
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K]
  {k s t b l j : ℕ} (β : K ≃ₗ[Trice] Signal k) {u : Kˣ}

theorem grade_finite_sum {V ι : Type} [AddCommGroup V] (S : Finset ι)
    (g : ι → V → Trice) (p : ∀ i, Grade j (g i)) :
    Grade j (fun z => ∑ i ∈ S, g i z) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact grade_const _ _
  | @insert i S d ih => simp only [sum_insert d];exact grade_add (p i) ih

omit [CharP K 3] [Algebra Trice K] in
theorem packet_grade {f : K → Trice} (p : Grade j f) (u : Kˣ) (b : ℕ) :
    Grade j (packet u b f) := by
  apply grade_finite_sum univ (fun i z => f (orbitList u z b i))
  intro i
  apply grade_pull p (fun z => orbitList u z b i)
  intro x y
  refine Fin.cases ?_ ?_ i <;> simp [orbitList,add_mul]

omit [CharP K 3] [Algebra Trice K] in
theorem packet_cubic {f : K → Trice} (p : Grade 3 f) (a : orderOf u=b) (e : 1 ≤ b)
    (v : Even b) : Grade 2 (packet u b f) := by
  apply grade_reflect (a:=0) (packet_grade p _ _)
  intro x
  rw [zero_sub,packet_even a e v,neg_sq,one_pow,one_mul]

omit [CharP K 3] in
include β in
theorem grade_no_kernel (f : K → Signal t) (d : Fin t → ℕ)
    (p : ∀ i, Grade (d i) (fun x => f x i)) (z : ∀ i, f 0 i=0)
    (h : ∀ x, x ≠ 0 → (∀ i, f x i=0) → False) :
    k ≤ ∑ i, d i := by
  by_contra! e
  obtain ⟨x,a,b⟩ := grade_warning (k:=k) d (fun i y => f (β.symm y) i)
    (fun i => grade_pull (p i) β.symm (map_add β.symm)) (by simp [z]) e
  exact h (β.symm x) ((map_ne_zero_iff _ β.symm.injective).mpr a) b

theorem packet_bound (a : orderOf u=b) (e : 3*l=b+1)
    (f : K → Signal t) (h : SideSafe β l f)
    (p : ∀ i, Grade 2 (packet u b (fun x => f x i))) : k ≤ 2*t := by
  have q := grade_no_kernel β (fun z i => packet u b (fun x => f x i) z)
    (fun _ => 2) p (fun _ => packet_zero e _ _) (fun _ c => packet_bad β a e f h c)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm t 2] using q

variable [Fintype K]

theorem side_quadratic (e : 3*l=b+1) (v : b ∣ Fintype.card K-1)
    (f : K → Signal t) (h : SideSafe β l f) (p : ∀ i, Grade 2 (fun x => f x i)) :
    k ≤ 2*t := by
  obtain ⟨u,a⟩ := orbit_root v
  exact packet_bound β a e f h (fun i => packet_grade (p i) _ _)

theorem side_cubic (e : 3*l=b+1) (v : b ∣ Fintype.card K-1) (b' : Even b)
    (f : K → Signal t) (h : SideSafe β l f) (p : ∀ i, Grade 3 (fun x => f x i)) :
    k ≤ 2*t := by
  obtain ⟨u,a⟩ := orbit_root v
  exact packet_bound β a e f h (fun i => packet_cubic (p i) a (by omega) b')

end FormalResearch.Discrete.Tight.Packed
