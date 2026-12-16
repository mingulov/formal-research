import FormalResearch.Discrete.PackedStripPoly

/-!
# Scaled quadratic aggregates have large polar rank or vanish identically
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype K] [Fintype ι] [Algebra Trice K]
  {k s l : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_polar (v : Fintype.card ι=3*l) (x : ι → K) {f : K → Trice} (p : Grade 2 f) :
    ∃ T : K →+ Trice, (∃ z, T z≠0) ∧ ∃ c : Fin k → K, ∀ y w,
      polar (stripSamples x f) y w = T (polyAdd (stripCoeff x c) y*w) := by
  let q (z) := f z-f 0
  have d : Grade 2 q := by
    unfold q
    simp only [sub_eq_add_neg]
    exact grade_add p (grade_const _ _)
  obtain ⟨T,u,c,m⟩ := strip_pair β d (sub_self _)
  refine ⟨T,u,c,?_⟩
  intro y w
  rw [← strip_normal v x f]
  change polar (stripSamples x q) y w = _
  calc
    _ = ∑ i, polar q (y*x i) (w*x i) := by
      simp only [polar,stripSamples,sum_sub_distrib,add_mul]
    _ = _ := by
      simp only [m,← map_sum]
      rw [← strip_expand,Finset.sum_mul]
      congr 1
      exact sum_congr rfl fun i _ => by ring

omit [CharP K 3] [Algebra Trice K] [Fintype K] in
theorem strip_vanish (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    {f : K → Trice} (p : Grade 2 f)
    (h : ∀ y w, polar (stripSamples x f) y w=0) :
    ∀ y, stripSamples x f y=0 := by
  have z : stripSamples x f 0=0 := by
    simp [stripSamples,v,nsmul_eq_mul,show (3:Trice)=0 by decide]
  intro y
  have e := h (-y) y
  rw [polar,neg_add_cancel,z,strip_even v m p] at e
  exact (show ∀ w : Trice, 0-w-w=0 → w=0 by decide) _ e

def stripRadical {V : Type} [AddCommGroup V] [Fintype V] (g : V → Trice) :=
  univ.filter (fun y => ∀ w, g (y+w)=g y+g w)

include β in
theorem strip_radical (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) {f : K → Trice} (p : Grade 2 f) :
    (∀ y, stripSamples x f y=0) ∨
      (3^s)^2 * (stripRadical (stripSamples x f)).card ≤ Fintype.card K := by
  obtain ⟨T,u,c,e⟩ := strip_polar β v x p
  by_cases d : ∃ z, polyAdd (stripCoeff x c) z≠0
  · right
    have q := orbit_field_size β
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans
      (strip_roots q (strip_band q h c) d)
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,strip_separate u ?_⟩
    intro w
    rw [← e,zero_mul,map_zero,polar,(mem_filter.mp hy).2 w]
    abel
  push Not at d
  left
  apply strip_vanish v m p
  intro y w
  rw [e,d,zero_mul,map_zero]

end FormalResearch.Discrete.Tight.Packed
