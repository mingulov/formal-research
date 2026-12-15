import FormalResearch.Discrete.StarDyedEdge

/-!
# Successful cycles have static colors

The missing color at a moving cut is forced by the other colors.
After freezing, the earlier role theorem applies to each color tuple.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable [Fintype C] [AddCommGroup C] [Fintype J] {W : Type} [Readout W k J] {T : Fin q → W}

omit [Fintype C] in
theorem frozen_step {X Y : Fin r → C}
    (h : ∀ i ≤ r, ∑ j, mixedWord X Y i j = 0) (j : Fin r) : X j = Y j := by
  have a := (h j.val j.isLt.le).trans (h (j.val+1) j.isLt).symm
  have v : ∑ i ∈ univ.erase j, mixedWord X Y j.val i =
      ∑ i ∈ univ.erase j, mixedWord X Y (j.val+1) i := by
    refine sum_congr rfl fun i hi => ?_
    have ne : i.val ≠ j.val := fun e => (mem_erase.mp hi).1 (Fin.ext e)
    simp [mixedWord,show i.val < j.val+1 ↔ i.val < j.val by omega]
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (mixedWord X Y (j.val+1))
    (mem_univ j),v,add_right_inj] at a
  simpa [mixedWord] using a

theorem frozen_colors {x : Layout (m+2) r (Dyed C J q)} (hr : r = k+3)
    (h : Windows (ordered r (shade T C)) m x) (i : Fin (m+2)) :
    tone (x i) = tone (x 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have u : i.castSucc + 1 = i.succ := Fin.ext
      (Fin.val_add_one_of_lt (Fin.castSucc_lt_last i))
    rw [← u,← ih]
    symm
    apply funext
    refine frozen_step ?_
    intro d hd
    have a : mixedWord (x i.castSucc) (x (i.castSucc+1)) d ∈ ordered r (shade T C) := by
      rcases hd.eq_or_lt with e|e
      · subst d
        rw [show mixedWord (x i.castSucc) (x (i.castSucc+1)) r = x (i.castSucc+1) from
          funext fun j => by simp [mixedWord,j.isLt]]
        exact h.member (by omega) _
      exact h i.castSucc ⟨d,e⟩
    have eq : mixedWord (tone (x i.castSucc)) (tone (x (i.castSucc+1))) d =
        tone (mixedWord (x i.castSucc) (x (i.castSucc+1)) d) := by
      funext j
      unfold tone mixedWord
      split <;> rfl
    rw [eq]
    exact ((shade_iff hr _ _).mp a).1.2

def blend (z : Layout l r C) (x : Layout l r J) (Y : Codes q l r) :
    Layout l r (Dyed C J q) := fun i j => (z i j,x i j,fun t => Y t i j)

def refold (l r q : ℕ) (C J : Type) :
    Layout l r C × Layout l r J × Codes q l r ≃ Layout l r (Dyed C J q) where
  toFun a := blend a.1 a.2.1 a.2.2
  invFun v := (fun i j => (v i j).1,fun i j => (v i j).2.1,fun t i j => (v i j).2.2 t)
  left_inv _ := rfl
  right_inv _ := rfl

def assign (k : ℕ) (z : Layout (m+2) r C) : Layout (m+2) r (Role k) :=
  fun i j => palette k (univ.image (z 0)) (z i j)

def Static (z : Layout (m+2) r C) : Prop := ∀ i, z i = z 0

theorem pass_static (hr : r = k+3) (z : Layout (m+2) r C) (x : Layout (m+2) r J)
    (Y : Codes q (m+2) r) (h : Windows (ordered r (shade T C)) m (blend z x Y)) :
    Static z ∧ Pass T (assign k z) x Y := by
  have fixed : Static z := frozen_colors hr h
  refine ⟨fixed,?_⟩
  intro i j
  let v := mixedWord (blend z x Y i) (blend z x Y (i+1)) j.val
  have vcol : tone v = z 0 := by
    funext a
    unfold tone v mixedWord
    split
    · exact congrFun (fixed (i+1)) a
    exact congrFun (fixed i) a
  have hp := ((shade_iff hr _ _).mp (h i j)).2
  change patch k v ∈ _ at hp
  rw [patch,vcol] at hp
  refine Eq.mpr (congrArg (· ∈ ordered r (graph T)) ?_) hp
  funext a
  unfold v
  simp only [Function.comp_apply,mixedWord]
  split <;> rfl

end FormalResearch.Discrete.Tight.Star
