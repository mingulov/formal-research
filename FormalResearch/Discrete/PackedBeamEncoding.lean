import FormalResearch.Discrete.PackedBeamSeeds

/-!
# Retaining the multiplicity on all subfield lines
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra Trice F] [Algebra Trice K] {n : ℕ}

/-- Two preimage coordinates reconstruct the ambient affine map. -/
theorem beam_encode (e : F →ₐ[Trice] K) (f : K → Trice)
    (p : ∀ g : F → Trice, BeamMany n g) :
    ∃ C : PivotLines K × BeamIndex → PivotBad f × PivotLines F × Fin n,
      Function.Injective C := by
  let g (d : PivotLines K) (z : F) := f (d.1.val*e z+d.2)
  unfold BeamMany at p
  choose W w using fun d => p (g d)
  let x (t : PivotLines K × BeamIndex) := (W t.1 t.2).1.val
  let y (t : PivotLines K × BeamIndex) (j : Fin 6) := t.1.1.val*e (x t j)+t.1.2
  have a (t) : x t 1-x t 0≠0 :=
    sub_ne_zero.mpr fun b => (by decide : (1:Fin 6)≠0)
      ((W t.1 t.2).1.property.2.1 b)
  have b (t) : Moments (y t) ∧ Function.Injective (y t) ∧ ∑ j, f (y t j)=0 := by
    obtain ⟨m,r,h⟩ := (W t.1 t.2).1.property
    have v : Moments (fun j => e (x t j)) := by
      intro j u
      simp only [x,← map_pow,← map_sum,m j u,map_zero]
    exact ⟨six_shift (six_scale v _) _,fun _ _ z => r
      (e.injective (mul_left_cancel₀ t.1.1.property (add_right_cancel z))),h⟩
  let C (t : PivotLines K × BeamIndex) : PivotBad f × PivotLines F × Fin n :=
    (⟨_,b t⟩,(⟨x t 1-x t 0,a t⟩,x t 0),(W t.1 t.2).2)
  refine ⟨C,?_⟩
  rintro ⟨d,i⟩ ⟨r,j⟩ h
  have hy : y (d,i)=y (r,j) :=
    congrArg (fun t : PivotBad f × PivotLines F × Fin n => t.1.val) h
  have hu : x (d,i) 0=x (r,j) 0 :=
    congrArg (fun t : PivotBad f × PivotLines F × Fin n => t.2.1.2) h
  have hz : x (d,i) 1-x (d,i) 0=x (r,j) 1-x (r,j) 0 :=
    congrArg (fun t : PivotBad f × PivotLines F × Fin n => t.2.1.1.val) h
  have l (t) : y t 1-y t 0=t.1.1.val*e (x t 1-x t 0) := by
    unfold y;rw [map_sub,mul_sub];ring
  have z := l (d,i)
  rw [hy,hz,l] at z
  have s : r.1.val=d.1.val :=
    mul_right_cancel₀ ((map_ne_zero_iff e e.injective).mpr (a (r,j))) z
  have v := congrFun hy 0
  change d.1.val*e (x (d,i) 0)+d.2=r.1.val*e (x (r,j) 0)+r.2 at v
  rw [s,hu] at v
  have m : d=r := Prod.ext (Subtype.ext s.symm) (add_left_cancel v)
  subst r
  refine Prod.ext rfl (w d (Prod.ext (Subtype.ext (funext ?_))
    (congrArg (fun t : PivotBad f × PivotLines F × Fin n => t.2.2) h)))
  intro k
  exact e.injective (mul_left_cancel₀ d.1.property (add_right_cancel (congrFun hy k)))

end FormalResearch.Discrete.Tight.Packed
