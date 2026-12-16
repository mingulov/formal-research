import FormalResearch.Discrete.PackedPivotRelations

/-!
# Every affine copy of the 81-element field contains a returning orbit
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K F : Type} [Field K] [Field F] [CharP F 3] [Algebra Trice F]
  [Algebra Trice K] [Fintype F]

theorem pivot_line (q : Fintype.card F=81) (e : F →ₐ[Trice] K) (a b : K) (g : a≠0)
    (f : K → Trice) :
    ∃ x : SixReturns K, (∑ i, f (x.val i)=0) ∧ ∀ i, ∃ v, x.val i=a*e v+b := by
  obtain ⟨u,r⟩ := orbit_root (K:=F) (b:=5) (by rw [q];decide)
  let L (v : F) := f (a*e v+b)
  let G (v : F) := algebraMap Trice F (L v)
  have p : ∀ x, (G x)^3=G x := by
    intro x
    unfold G
    rw [← map_pow,ZMod.pow_card]
  obtain ⟨v,z,h,m⟩ := pivot_scalar q r G p
  let y (i : Fin 6) := z*(pivotSeed u i+v)
  have w : Function.Injective y :=
    fun _ _ d => orbit_injective (l:=2) r (by decide) (z:=1) one_ne_zero
      (add_right_cancel (mul_left_cancel₀ h d))
  have t : Moments y := six_scale (six_shift
    (orbit_moments (l:=2) r (by decide) (z:=1)) v) z
  have j : Moments (fun i => e (y i)) := by
    intro i hi
    simp only [← map_pow,← map_sum,t i hi,map_zero]
  let x (i : Fin 6) := a*e (y i)+b
  have d : Function.Injective x :=
    fun _ _ u => w (e.injective (mul_left_cancel₀ g (add_right_cancel u)))
  refine ⟨⟨x,six_shift (six_scale j a) b,d⟩,?_,fun i => ⟨y i,rfl⟩⟩
  apply (algebraMap Trice F).injective
  rw [map_sum,map_zero]
  exact m

variable [Fintype K] {k : ℕ}

omit [Field F] [CharP F 3] [Algebra Trice F] [Fintype F] in
theorem pivot_embedding (β : K ≃ₗ[Trice] Signal k) (d : 4∣k) :
    Nonempty (GaloisField 3 4 →ₐ[Trice] K) := by
  have t : Module.finrank Trice K = k := by
    have m := FiniteField.pow_finrank_eq_card 3 K
    rw [orbit_field_size β] at m
    exact Nat.pow_right_injective (by decide : 2≤3) m
  exact FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [GaloisField.finrank 3 (by decide : 4≠0),t];exact d)

end FormalResearch.Discrete.Tight.Packed
