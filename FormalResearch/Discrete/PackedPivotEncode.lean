import FormalResearch.Discrete.PackedPivotArbitrary

/-!
# Encoding all orientations of the affine-line witnesses
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev PivotLines (K : Type) [Field K] := {a : K // a≠0} × K
abbrev PivotBad {K : Type} [Field K] (f : K → Trice) :=
  {x : Fin 6 → K // Moments x ∧ Function.Injective x ∧ ∑ i, f (x i)=0}

variable {K F : Type} [Field K] [Field F] [CharP F 3] [Algebra Trice F]
  [Algebra Trice K] [Fintype F]

theorem pivot_encode (q : Fintype.card F=81) (e : F →ₐ[Trice] K) (f : K → Trice) :
    ∃ C : PivotLines K × Equiv.Perm (Fin 6) → PivotBad f × PivotLines F,
      Function.Injective C := by
  choose x m g using fun t : PivotLines K => pivot_line q e t.1.val t.2 t.1.property f
  choose z h using g
  let y (t : PivotLines K × Equiv.Perm (Fin 6)) (i : Fin 6) := (x t.1).val (t.2 i)
  let u (t : PivotLines K × Equiv.Perm (Fin 6)) (i : Fin 6) := z t.1 (t.2 i)
  have r (t) (i) : y t i=t.1.1.val*e (u t i)+t.1.2 := h t.1 (t.2 i)
  have k (t) : Function.Injective (y t) :=
    (x t.1).property.2.comp t.2.injective
  have a (t) : u t 1-u t 0≠0 := by
    intro b
    apply (by decide : (1:Fin 6)≠0)
    apply k t
    rw [r,r,sub_eq_zero.mp b]
  have w (t) : Moments (y t) ∧ Function.Injective (y t) ∧ ∑ i, f (y t i)=0 := by
    refine ⟨?_,k t,?_⟩
    · intro j b
      exact (Fintype.sum_equiv t.2 _ (fun i => ((x t.1).val i)^j) (fun _ => rfl)).trans
        ((x t.1).property.1 j b)
    exact (Fintype.sum_equiv t.2 _ (fun i => f ((x t.1).val i)) (fun _ => rfl)).trans (m t.1)
  let C (t : PivotLines K × Equiv.Perm (Fin 6)) : PivotBad f × PivotLines F :=
    (⟨y t,w t⟩,⟨u t 1-u t 0,a t⟩,u t 0)
  refine ⟨C,?_⟩
  rintro ⟨d,σ⟩ ⟨b,τ⟩ eq
  have hy : y (d,σ)=y (b,τ) := congrArg (fun t : PivotBad f × PivotLines F => t.1.val) eq
  have hu : u (d,σ) 0=u (b,τ) 0 := congrArg (fun t : PivotBad f × PivotLines F => t.2.2) eq
  have hz : u (d,σ) 1-u (d,σ) 0=u (b,τ) 1-u (b,τ) 0 :=
    congrArg (fun t : PivotBad f × PivotLines F => t.2.1.val) eq
  have l (t) : y t 1-y t 0=t.1.1.val*e (u t 1-u t 0) := by
    rw [r,r,map_sub,mul_sub];ring
  have j := l (d,σ)
  rw [hy,hz,l] at j
  have s : b.1.val=d.1.val := mul_right_cancel₀
    ((map_ne_zero_iff e e.injective).mpr (a (b,τ))) j
  have v := congrFun hy 0
  rw [r,r,hu] at v
  change d.1.val*e (u (b,τ) 0)+d.2=b.1.val*e (u (b,τ) 0)+b.2 at v
  rw [s] at v
  have g' : d=b := Prod.ext (Subtype.ext s.symm) (add_left_cancel v)
  subst b
  refine Prod.ext rfl ?_
  exact Equiv.ext fun i => (x d).property.2 (congrFun hy i)

end FormalResearch.Discrete.Tight.Packed
