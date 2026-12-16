import FormalResearch.Discrete.PackedArcRelations

/-!
# Every affine copy of the order-729 subfield contains a missed return
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K F : Type} [Field K] [Field F] [CharP F 3] [Algebra Trice F]
  [Algebra Trice K] [Fintype F]

theorem arc_line (q : Fintype.card F=729) (e : F →ₐ[Trice] K) (a b : K) (g : a≠0)
    (f : K → Trice) :
    ∃ x : SixReturns K, (∑ i, f (x.val i)=0) ∧ ∀ i, ∃ v, x.val i=a*e v+b := by
  obtain ⟨u,r⟩ := peak_root q
  obtain ⟨i,j⟩ := six_root (K:=F) (by rw [q];decide)
  let L (v : F) := f (a*e v+b)
  let G (v : F) := algebraMap Trice F (L v)
  have p : ∀ x, (G x)^3=G x := by
    intro x
    unfold G
    rw [← map_pow,ZMod.pow_card]
  obtain ⟨v,z,h,m⟩ := arc_scalar q r j G p
  let y (k : Fin 6) := z*(sixSeed i u k+v)
  have w : Function.Injective y :=
    fun _ _ d => arc_seed r j
      (add_right_cancel (mul_left_cancel₀ h d))
  have t : Moments y := six_scale (six_shift (six_seed j u) v) z
  have w' : Moments (fun i => e (y i)) := by
    intro i hi
    simp only [← map_pow,← map_sum,t i hi,map_zero]
  let x (i : Fin 6) := a*e (y i)+b
  have d : Function.Injective x :=
    fun _ _ u => w (e.injective (mul_left_cancel₀ g (add_right_cancel u)))
  refine ⟨⟨x,six_shift (six_scale w' a) b,d⟩,?_,fun i => ⟨y i,rfl⟩⟩
  apply (algebraMap Trice F).injective
  rw [map_sum,map_zero]
  exact m

variable [Fintype K] {k : ℕ}

omit [Field F] [CharP F 3] [Algebra Trice F] [Fintype F] in
theorem arc_embedding (β : K ≃ₗ[Trice] Signal k) (d : 6∣k) :
    Nonempty (GaloisField 3 6 →ₐ[Trice] K) := by
  have t : Module.finrank Trice K = k := by
    have m := FiniteField.pow_finrank_eq_card 3 K
    rw [orbit_field_size β] at m
    exact Nat.pow_right_injective (by decide : 2≤3) m
  exact FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [GaloisField.finrank 3 (by decide : 6≠0),t];exact d)

end FormalResearch.Discrete.Tight.Packed
