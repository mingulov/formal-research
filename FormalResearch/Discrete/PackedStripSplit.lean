import FormalResearch.Discrete.PackedStripFamily

/-!
# Splitting an arbitrary proper field extension
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] (e : F →+* K)

theorem strip_split (d : ¬Function.Surjective e) :
    ∃ U : K →+ F, (∀ a, U (e a)=a) ∧ (∀ a z, U (e a*z)=a*U z) ∧
      ∃ w : K, U w=0 ∧ w≠0 := by
  let : Algebra F K := e.toAlgebra
  let E := Algebra.linearMap F K
  have i : Function.Injective E := e.injective
  obtain ⟨L,h⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr i)
  let U := L.toAddMonoidHom
  have q (a) : U (e a)=a := DFunLike.congr_fun h a
  have p (a z) : U (e a*z)=a*U z := by
    change L (algebraMap F K a*z)=a*L z
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  refine ⟨U,q,p,?_⟩
  unfold Function.Surjective at d
  push Not at d
  obtain ⟨x,m⟩ := d
  exact ⟨x-e (U x),by rw [map_sub,q,sub_self],sub_ne_zero.mpr (Ne.symm (m _))⟩

theorem strip_embedded {ι : Type} [Fintype ι] {x : ι → F} (m : Moments x) :
    Moments (fun i => e (x i)) := by
  intro j t
  simp only [← map_pow,← map_sum,m j t,map_zero]

variable {k : ℕ} [Algebra Trice K] (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_detect {w : K} (b : w≠0) :
    ∃ T : K →+ Trice, T w≠0 := by
  obtain ⟨i,h⟩ : ∃ i, β w i≠0 := by
    by_contra! p
    exact b (β.injective ((funext p).trans β.map_zero.symm))
  exact ⟨⟨⟨fun z => β z i,by simp⟩,by intros;simp⟩,h⟩

end FormalResearch.Discrete.Tight.Packed
