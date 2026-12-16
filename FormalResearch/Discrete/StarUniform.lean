import FormalResearch.Discrete.StarForcing

/-!
# Uniformity of all mask differences

The local pair tables are independent even though the triangles share
a role and the phase variables have only two coordinates.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

variable [NeZero l] (f : Frame k d e) (loc : Role k ≃ Fin r) {u : Fin l → Role k → J}

theorem output_add (u : Fin l → Role k → J) (M N : Bank d e (PairTable J)) :
    output f loc u (M+N) = output f loc u M + output f loc u N := by
  apply Prod.ext <;> funext j <;> simp only [output,result,link,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,pairDiff_add] <;> rfl

theorem result_onto (hl : 2 ≤ l) (hu : GoodIDs u) :
    Function.Surjective (result loc u) := by
  rintro ⟨x,y,z⟩
  obtain ⟨a,ha⟩ := pairDiff_onto loc hl hu (a:=core 0) (b:=core 1) (by simp [core]) x
  obtain ⟨b,hb⟩ := pairDiff_onto loc hl hu (a:=core 0) (b:=core 2) (by simp [core]) y
  obtain ⟨c,hc⟩ := pairDiff_onto loc hl hu (a:=core 1) (b:=core 2) (by simp [core]) z
  exact ⟨(a,b,c),by simp [result,ha,hb,hc]⟩

theorem link_onto (hl : 2 ≤ l) (hu : GoodIDs u) (j : Fin e) :
    Function.Surjective (link f loc u j) := by
  rintro ⟨x,y⟩
  have g := pairDiff_onto loc hl hu (a:=spare f j) (b:=hub f) (by simp [spare,hub])
  obtain ⟨a,ha⟩ := g x
  obtain ⟨b,hb⟩ := g y
  exact ⟨(a,b),by simp [link,ha,hb]⟩

theorem output_onto (hl : 2 ≤ l) (hu : GoodIDs u) :
    Function.Surjective (output f loc u) := by
  rintro ⟨x,y⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun j =>
    result_onto (sites f j loc) hl (line_good f j hu) (x j)
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice fun j => link_onto f loc hl hu j (y j)
  exact ⟨(g,w),Prod.ext (funext hg) (funext hw)⟩

theorem mask_uniform [Fintype J] (hl : 2 ≤ l) (hu : GoodIDs u) :
    (uniform (Bank d e (PairTable J))).map (output f loc u) = uniform (Bank d e Trice) :=
  uniform_add _ (output_add f loc u) (output_onto f loc hl hu)

theorem bank_card (d e : ℕ) : Fintype.card (Bank d e Trice) = 3^(3*d+2*e) := by
  simp only [Bank,Triple,Pairing,Trice,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [pow_add,pow_mul,pow_mul]
  norm_num

end FormalResearch.Discrete.Tight.Star
