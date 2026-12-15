import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# An averaging device for pointwise spectral laws

A spectral frame need not be chosen measurably. Extend ordinary integration
on [0,1] positively to bounded functions by Riesz extension. We do not
assume countable additivity for this extension: we use positivity, finite
linearity and uniform limits only. Extending the resulting linear map to
all functions simplifies notation. Positivity is used only on functions
bounded on the indicated interval.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set Filter MeasureTheory
open scoped Topology

structure Avg (a : ℝ) where
  L : (ℝ → ℝ) →ₗ[ℝ] ℝ
  const : ∀ c : ℝ, L (fun _ => c) = c
  pos : ∀ f : ℝ → ℝ, ∀ b : ℝ, (∀ x ∈ Icc a 1, 0 ≤ f x ∧ f x ≤ b) → 0 ≤ L f

variable {a : ℝ}

theorem Avg.congr (m : Avg a) {f g : ℝ → ℝ} (he : ∀ x ∈ Icc a 1, f x = g x) :
    m.L f = m.L g := by
  have p := m.pos (f-g) 0 (fun x hx => by simp [he x hx])
  have q := m.pos (g-f) 0 (fun x hx => by simp [he x hx])
  rw [map_sub] at p q
  exact le_antisymm (sub_nonneg.mp q) (sub_nonneg.mp p)

theorem Avg.lower (m : Avg a) (f : ℝ → ℝ) (c b : ℝ)
    (hf : ∀ x ∈ Icc a 1, c ≤ f x ∧ f x ≤ b) : c ≤ m.L f := by
  have v := m.pos (f - fun _ => c) (b-c)
    (fun x hx => ⟨sub_nonneg.mpr (hf x hx).1,sub_le_sub_right (hf x hx).2 c⟩)
  rw [map_sub,m.const] at v
  exact sub_nonneg.mp v

theorem Avg.upper (m : Avg a) (f : ℝ → ℝ) (c b : ℝ)
    (hf : ∀ x ∈ Icc a 1, c ≤ f x ∧ f x ≤ b) : m.L f ≤ b := by
  have v := m.pos ((fun _ => b) - f) (b-c)
    (fun x hx => ⟨sub_nonneg.mpr (hf x hx).2,sub_le_sub_left (hf x hx).1 b⟩)
  rw [map_sub,m.const] at v
  exact sub_nonneg.mp v

theorem Avg.abs_le (m : Avg a) {f : ℝ → ℝ} {b : ℝ}
    (hf : ∀ x ∈ Icc a 1, |f x| ≤ b) : |m.L f| ≤ b := by
  have v := fun x hx => abs_le.mp (hf x hx)
  exact abs_le.mpr ⟨m.lower f (-b) b v,m.upper f (-b) b v⟩

theorem Avg.nonneg (m : Avg a) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a 1)) (hf : ∀ x ∈ Icc a 1, 0 ≤ f x) : 0 ≤ m.L f := by
  obtain ⟨b,hb⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact m.pos f b (fun x hx => ⟨hf x hx,hb ⟨x,hx,rfl⟩⟩)

theorem Avg.mono (m : Avg a) {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a 1)) (hd : ContinuousOn g (Icc a 1))
    (hf : ∀ x ∈ Icc a 1, f x ≤ g x) : m.L f ≤ m.L g := by
  have u := m.nonneg (hd.sub hc) (fun x hx => sub_nonneg.mpr (hf x hx))
  rwa [map_sub,sub_nonneg] at u

private def boundedTests : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ b : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ b}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b+c,fun x hx => (abs_add_le (f x) (g x)).trans (add_le_add (hb x hx) (hc x hx))⟩
  smul_mem' := by
    rintro r f ⟨b,hb⟩
    refine ⟨|r|*b,fun x hx => ?_⟩
    change |r*f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)

private def contTests : Submodule ℝ boundedTests where
  carrier := {f | ContinuousOn (f : ℝ → ℝ) (Icc (0:ℝ) 1)}
  zero_mem' := continuousOn_const
  add_mem' := fun _ _ hf hg => ContinuousOn.add hf hg
  smul_mem' := fun r _ hf => continuousOn_const.mul hf

private def testCone : PointedCone ℝ boundedTests where
  carrier := {f | ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (f : ℝ → ℝ) x}
  zero_mem' := fun _ _ => le_rfl
  add_mem' := fun hf hg x hx => add_nonneg (hf x hx) (hg x hx)
  smul_mem' := fun ⟨_,hr⟩ _ hf x hx => mul_nonneg hr (hf x hx)

private def usual : contTests →ₗ[ℝ] ℝ where
  toFun := fun f => ∫ x in (0:ℝ)..1, (f.val.val x)
  map_add' := by
    intro f g
    have cf : ContinuousOn f.val.val (Icc (0:ℝ) 1) := f.property
    have cg : ContinuousOn g.val.val (Icc (0:ℝ) 1) := g.property
    exact intervalIntegral.integral_add (cf.intervalIntegrable_of_Icc zero_le_one)
      (cg.intervalIntegrable_of_Icc zero_le_one)
  map_smul' := by
    intro r f
    exact intervalIntegral.integral_const_mul r f.val.val

/-- Positive extension of uniform averaging, used only through finite
linearity, uniform estimates, and agreement on continuous functions. -/
theorem avg_exists :
    ∃ m : Avg 0, ∀ f : ℝ → ℝ, ContinuousOn f (Icc (0:ℝ) 1) →
      m.L f = ∫ u in (0:ℝ)..1, f u := by
  have pos (f : contTests) (hf : f.val ∈ testCone) : 0 ≤ usual f :=
    intervalIntegral.integral_nonneg zero_le_one hf
  have den (g : boundedTests) : ∃ f : contTests, f.val + g ∈ testCone := by
    obtain ⟨b,hb⟩ := g.property
    let f : boundedTests := ⟨fun _ => b, |b|, fun _ _ => le_rfl⟩
    refine ⟨⟨f,continuousOn_const⟩,fun x hx => ?_⟩
    change 0 ≤ b + g.val x
    linarith [(abs_le.mp (hb x hx)).1]
  obtain ⟨v,hv,pv⟩ := riesz_extension testCone ⟨contTests,usual⟩ pos den
  obtain ⟨w,hw⟩ := v.exists_extend
  have ew (f : boundedTests) : w f.val = v f := DFunLike.congr_fun hw f
  have integr (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
      w f = ∫ u in (0:ℝ)..1, f u := by
    obtain ⟨b,hb⟩ := (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
    let fb : boundedTests := ⟨f,b,fun x hx => hb ⟨x,hx,rfl⟩⟩
    exact (ew fb).trans (hv ⟨fb,hf⟩)
  refine ⟨⟨w,?_,?_⟩,integr⟩
  · intro c
    rw [integr _ continuousOn_const]
    simp
  · intro f b hb
    let fb : boundedTests := ⟨f,b,fun x hx => (abs_of_nonneg (hb x hx).1).le.trans (hb x hx).2⟩
    change 0 ≤ w fb.val
    rw [ew]
    exact pv fb (fun x hx => (hb x hx).1)

end FormalResearch.Quantum.Erasure
