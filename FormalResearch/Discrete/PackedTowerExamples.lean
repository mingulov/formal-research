import FormalResearch.Discrete.PackedTowerAttain

/-!
# Sharp infinite towers and a semiprimitive counterexample
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k a t s : ℕ} (β : K ≃ₗ[Trice] Signal k)

/-- Every power-of-three length, including the smallest possible field. -/
theorem tower_three (h : a<k) : DegreeSharp β (3^a) (2*a+2) k := by
  simpa only [mul_one] using tower_sharp β (l:=1) (j:=1) (r:=1)
    (by decide) (by decide) (by decide) (by decide) (one_dvd k) (by omega : a*1<k)

theorem tower_three_width (f : K → Signal t) (h : SideSafe β (3^a) f)
    (p : ∀ i, Grade (2*a+3) (fun x => f x i)) : k≤a+2*t := by
  rw [← mul_one (3^a)] at h
  simpa only [mul_one] using tower_width β (l:=1) (b:=2) (r:=1) (by decide) (by decide)
    (by decide) (one_dvd k) f h (fun i => Or.inr ⟨by decide,p i⟩)

theorem tower_two (γ : K ≃ₗ[Trice] Signal (2*s)) (e : 4∣2*s) (h : a*4<2*s) :
    DegreeSharp γ (3^a*2) (2*a+2) s :=
  tower_half_sharp γ (j:=2) (r:=4) (by decide) (by decide) (by decide) (by decide) e h

/-- Even at compatible orders with the inverse a Frobenius conjugate,
not a single width of cubic symbols suffices. Four is optimal. -/
theorem tower_six (γ : K ≃ₗ[Trice] Signal (2*s)) (e : 16∣2*s) (u : 1≤s) :
    (3*6-1 ∣ 3^(2*s)-1) ∧ (3*6-1 ∣ 3^8+1) ∧ DegreeSharp γ 6 4 s := by
  obtain ⟨m,y⟩ := e
  have h : 4<2*s := by omega
  have z : 4∣2*s := by omega
  refine ⟨?_,by decide,tower_two γ (a:=1) z h⟩
  rw [y]
  exact trace_multiple (by decide : 3*6-1 ∣ 3^16-1) m

theorem tower_four (e : 5∣k) (h : a*5<k) :
    DegreeSharp β (3^a*4) (2*a+3) k := by
  have z : 1≤3^a*4 := by exact Nat.mul_pos (by positivity) (by decide)
  refine ⟨⟨_,trace_full β z,?_⟩,?_⟩
  · intro i
    exact grade_push (tower_four_grade a) (fun y => β y i) (by intro x y;rw [map_sub];rfl)
  intro t f p
  rw [show 2*a+3-1=2*a+2 by omega] at p
  have v : 11 ∣ 3^5-1 := by decide
  exact tower_obstruction β (by decide) v (by decide) e
    (trace_odd_period (by decide) v (by decide)) h f p

end FormalResearch.Discrete.Tight.Packed
