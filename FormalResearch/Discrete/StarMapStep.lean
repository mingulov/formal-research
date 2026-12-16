import FormalResearch.Discrete.StarCharts

/-!
# A shared shadow freezes the role permutation

Ordered blocks differ at a single slot. The common shadow agrees
on the other roles and the blank determines the last one.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


theorem paper_none (x : Role k → J) (a : Role k) : none ∈ paper x a :=
  mem_image.mpr ⟨a,mem_univ _,by simp [omitID]⟩

theorem paper_place (x : Fin r → J) (loc : Role k ≃ Fin r) (j : Fin r) (v : J) :
    some v ∈ paper (x ∘ loc) (loc.symm j) ↔ ∃ i, i ≠ j ∧ x i = v := by
  rw [paper_mem]
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨loc a,fun he => h (loc.eq_symm_apply.mpr he),e⟩
  rintro ⟨i,h,e⟩
  exact ⟨loc.symm i,fun he => h (loc.symm.injective he),by simp [e]⟩

theorem mapped_agree {x y : Fin r → J} {σ : Atlas k J} {g h : Role k ≃ Fin r}
    (a : Mapped σ (x ∘ g)) (b : Mapped σ (y ∘ h))
    (j : Fin r) (e : ∀ i, i ≠ j → x i = y i) : g = h := by
  have eq : paper (x ∘ g) (g.symm j) = paper (y ∘ h) (h.symm j) := by
    ext z
    cases z with
    | none => exact iff_of_true (paper_none _ _) (paper_none _ _)
    | some z =>
      rw [paper_place,paper_place]
      exact ⟨fun ⟨i,v,w⟩ => ⟨i,v,(e i v).symm.trans w⟩,
        fun ⟨i,v,w⟩ => ⟨i,v,(e i v).trans w⟩⟩
  have agree := chart_equal a.1 b.1 eq ((a.2 _).symm.trans
    ((congrArg σ eq).trans (b.2 _)))
  have inj : Function.Injective y := by
    intro u v ey
    have := b.1 (a₁:=h.symm u) (a₂:=h.symm v) (by simpa using ey)
    exact h.symm.injective this
  apply Equiv.ext
  intro i
  have t := congrFun agree i
  rw [omitID,omitID] at t
  by_cases u : i = g.symm j
  · have v : i = h.symm j := by
      by_contra v
      simp [u,show g.symm j ≠ h.symm j from u ▸ v] at t
    exact (g.eq_symm_apply.mp u).trans (h.eq_symm_apply.mp v).symm
  have v : i ≠ h.symm j := by
    intro v
    rw [if_neg u,if_pos v] at t
    contradiction
  rw [if_neg u,if_neg v] at t
  exact inj ((e _ (fun g' => u (g.eq_symm_apply.mpr g'))).symm.trans (Option.some.inj t))

theorem mapped_unique {x : Fin r → J} {σ : Atlas k J} {g h : Role k ≃ Fin r}
    (a : Mapped σ (x ∘ g)) (b : Mapped σ (x ∘ h)) : g = h :=
  mapped_agree a b (g (core 0)) (fun _ _ => rfl)

theorem mapped_step {x y : Fin r → J} {σ : Atlas k J} {g h : Role k ≃ Fin r}
    (i : Fin r) (a : Mapped σ (mixedWord x y i.val ∘ g))
    (b : Mapped σ (mixedWord x y (i.val+1) ∘ h)) : g = h := by
  refine mapped_agree a b i ?_
  intro j hj
  have ne : j.val ≠ i.val := fun z => hj (Fin.ext z)
  simp [mixedWord,show j.val < i.val+1 ↔ j.val < i.val by omega]

end FormalResearch.Discrete.Tight.Star
