import FormalResearch.Discrete.StarNear

/-!
# A uniform bank on a locally clean layout

No global injectivity of any individual role is required.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable [NeZero l] (f : Frame k d e) (loc : Role k ≃ Fin r) {u : Fin l → Role k → J}

theorem near_result_onto (hl : 2 ≤ l) (hu : LocallyClean u) :
    Function.Surjective (result loc u) := by
  rintro ⟨x,y,z⟩
  obtain ⟨a,ha⟩ := near_pair_onto loc hl hu (a:=core 0) (b:=core 1) (by simp [core]) x
  obtain ⟨b,hb⟩ := near_pair_onto loc hl hu (a:=core 0) (b:=core 2) (by simp [core]) y
  obtain ⟨c,hc⟩ := near_pair_onto loc hl hu (a:=core 1) (b:=core 2) (by simp [core]) z
  exact ⟨(a,b,c),by simp [result,ha,hb,hc]⟩

theorem near_link_onto (hl : 2 ≤ l) (hu : LocallyClean u) (j : Fin e) :
    Function.Surjective (link f loc u j) := by
  rintro ⟨x,y⟩
  have g := near_pair_onto loc hl hu (a:=spare f j) (b:=hub f) (by simp [spare,hub])
  obtain ⟨a,ha⟩ := g x
  obtain ⟨b,hb⟩ := g y
  exact ⟨(a,b),by simp [link,ha,hb]⟩

theorem near_output_onto (hl : 2 ≤ l) (hu : LocallyClean u) :
    Function.Surjective (output f loc u) := by
  rintro ⟨x,y⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun j =>
    near_result_onto (sites f j loc) hl (line_near f j hu) (x j)
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice fun j => near_link_onto f loc hl hu j (y j)
  exact ⟨(g,w),Prod.ext (funext hg) (funext hw)⟩

theorem near_mask_uniform [Fintype J] (hl : 2 ≤ l) (hu : LocallyClean u) :
    (uniform (Bank d e (PairTable J))).map (output f loc u) = uniform (Bank d e Trice) :=
  uniform_add _ (output_add f loc u) (near_output_onto f loc hl hu)

end FormalResearch.Discrete.Tight.Star
