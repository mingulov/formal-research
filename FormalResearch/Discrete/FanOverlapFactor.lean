import FormalResearch.Discrete.FanOverlapMoment

/-!
# Splitting independent coordinate sets, even under a pinned prior
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

theorem overlap_splice (q : I → Law V) (S : Finset I) (f : (I → V) → ℝ) :
    (block q).av f =
    (block q).av (fun x => (block q).av (fun y => f (splice S x y))) := by
  let r := block q
  have h : (r.independent r).av (fun z => f z.1) =
      (r.independent r).av (fun z => f (splice S z.1 z.2)) := by
    unfold Law.av
    rw [← Equiv.sum_comp (swap S)]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    simp only [Law.independent,swap,Equiv.coe_fn_mk,r,swap_weight]
  simp only [Law.independent_av,Law.av_const] at h
  exact h

theorem overlap_independent (q : I → Law V) (S : Finset I) (f g : (I → V) → ℝ)
    (u : ∀ x y, f (splice S x y) = f x)
    (v : ∀ x y, g (splice S x y) = g y) :
    (block q).av (fun z => f z * g z) = (block q).av f * (block q).av g := by
  rw [overlap_splice q S (fun z => f z * g z)]
  simp only [u,v,Law.av_scale]
  simp only [Law.av,sum_mul,mul_assoc]

theorem overlap_single (q : I → Law V) (i : I) (f : V → ℝ) :
    (block q).av (fun x => f (x i)) = (q i).av f := by
  simpa using brush_extract (i:=i) q ∅ (by simp) f (fun _ => 1)

theorem overlap_double (q : I → Law V) (h : i ≠ j) (f : V → V → ℝ) :
    (block q).av (fun x => f (x i) (x j)) =
      (q i).av (fun y => (q j).av (f y)) := by
  rw [overlap_splice q {j} (fun x => f (x i) (x j))]
  simp only [splice,mem_singleton,h,↓reduceIte]
  simp_rw [overlap_single q j]
  exact overlap_single q i (fun y => (q j).av (f y))

theorem overlap_pair_avg (q : Fin 2 → I → Law V) (h : i ≠ j)
    (f : (I → V) → V → V → ℝ) :
    (brushPrior q).av (fun z => f (z 1) (z 0 i) (z 0 j)) =
      (q 0 i).av (fun y => (q 0 j).av
        (fun z => (block (q 1)).av (fun x => f x y z))) := by
  rw [brushPrior,block_push]
  refine Eq.trans ?_ (overlap_double (q 0) h
    (fun y z => (block (q 1)).av (fun x => f x y z)))
  apply Law.av_congr
  intro y _
  rw [block_push]
  apply Law.av_congr
  intro x _
  exact Law.av_const (block (earlier (earlier (fun j => block (q j))))) (f x (y i) (y j))

theorem overlap_turn (q : Law (I → V)) (u v : Law V)
    (f : (I → V) → V → V → ℝ) :
    u.av (fun y => v.av (fun z => q.av (fun x => f x y z))) =
      q.av (fun x => u.av (fun y => v.av (f x y))) := by
  rw [Law.av_comm q]
  apply Law.av_congr
  intro y _
  exact (Law.av_comm q v (fun x z => f x y z)).symm

end FormalResearch.Discrete.Paths.Fan
