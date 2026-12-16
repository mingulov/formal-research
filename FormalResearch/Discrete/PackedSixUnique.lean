import FormalResearch.Discrete.PackedSixCover

/-!
# Recovering all four parameters of a distinct six-point return
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {i j t u z w v r : K}

omit [CharP K 3] in
theorem six_center_read (v z i t : K) :
    -(sixChart v z i t 4 + sixChart v z i t 5)=-(v+v) := by
  simp [sixChart,sixSeed,sixFrame]
  ring

omit [CharP K 3] in
theorem six_scale_read (v z i t : K) : sixChart v z i t 0=z+v := by
  simp [sixChart,sixSeed,sixFrame]

theorem six_read (h : i^2= -1) (t : K) :
    -(t+t^3)+i*(i*(t-t^3))=t ∧ -(t+t^3)-i*(i*(t-t^3))=t^3 := by
  rw [← mul_assoc,← sq,h]
  constructor
  · calc
      _ = -(t+t) := by ring
      _ = _ := by rw [plane_double,neg_neg]
  · calc
      _ = -(t^3+t^3) := by ring
      _ = _ := by rw [plane_double,neg_neg]

theorem six_seed_unique (h : i^2= -1) (g : j^2= -1) (p : t^9≠t)
    (e : sixSeed i t=sixSeed j u) : i=j ∧ t=u := by
  have s : t^4=u^4 := congrFun e 1
  have c : t+t^3=u+u^3 := by
    have x : 1+t^4+(t+t^3)=1+u^4+(u+u^3) := congrFun e 2
    rw [s] at x
    exact add_left_cancel x
  have w : i*(t-t^3)=j*(u-u^3) := congrFun e 4
  obtain ⟨a,b⟩ := six_read h t
  obtain ⟨m,n⟩ := six_read g u
  rw [c,w] at a b
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans g.symm) with q|q
  · rw [q] at a
    exact ⟨q,a.symm.trans m⟩
  rw [q,neg_mul,← sub_eq_add_neg] at a
  rw [q,neg_mul,sub_neg_eq_add] at b
  have l : t=u^3 := a.symm.trans n
  have y : t^3=u := b.symm.trans m
  exact (p (by rw [show 9=3*3 by decide,pow_mul,y,← l])).elim

theorem six_unique (h : i^2= -1) (g : j^2= -1) (p : t^9≠t) (a : z ≠ 0)
    (e : sixChart v z i t=sixChart r w j u) : v=r ∧ z=w ∧ i=j ∧ t=u := by
  have m := six_center_read v z i t
  rw [e,six_center_read,plane_double,plane_double,neg_neg,neg_neg] at m
  subst r
  have n := six_scale_read v z i t
  rw [e,six_scale_read] at n
  have y := add_right_cancel n
  subst w
  refine ⟨rfl,rfl,six_seed_unique h g p ?_⟩
  funext l
  exact mul_left_cancel₀ a (add_right_cancel (congrFun e l))

end FormalResearch.Discrete.Tight.Packed
