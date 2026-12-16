import FormalResearch.Discrete.ClockLower

/-!
# A family of triangles with one shared role

Each of d pairs of leaves forms a local three-role clock together with
the hub. Any spare roles have ordinary independent masks to the hub.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

abbrev Site (d e : ℕ) := ((Fin d × Bool) ⊕ Fin e) ⊕ Unit
abbrev Frame (k d e : ℕ) := Site d e ≃ Role k

def hub (f : Frame k d e) := f (.inr ())
def leaf (f : Frame k d e) (j : Fin d) (b : Bool) := f (.inl (.inl (j,b)))
def spare (f : Frame k d e) (j : Fin e) := f (.inl (.inr j))

theorem frame_size (f : Frame k d e) : k+3 = 2*d+e+1 := by
  have n := Fintype.card_congr f
  simp only [Site,Role,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    Fintype.card_bool] at n
  omega

def frame (h : k+3 = 2*d+e+1) : Frame k d e :=
  Fintype.equivOfCardEq (by
    simp only [Site,Role,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
      Fintype.card_bool]
    omega)

theorem triple_perm {a b c : Role k} (h : a ≠ b) (g : a ≠ c) (u : b ≠ c) :
    ∃ σ : Equiv.Perm (Role k), σ (core 0) = a ∧ σ (core 1) = b ∧ σ (core 2) = c := by
  let v := Equiv.swap (core 0) a
  let w := v.trans (Equiv.swap (v (core 1)) b)
  have va : v (core 0) = a := Equiv.swap_apply_left _ _
  have wa : w (core 0) = a := by
    change Equiv.swap _ _ (v (core 0)) = _
    rw [va,Equiv.swap_apply_of_ne_of_ne _ h]
    rw [← va]
    exact v.injective.ne (by simp [core])
  have wb : w (core 1) = b := Equiv.swap_apply_left _ _
  refine ⟨w.trans (Equiv.swap (w (core 2)) c),?_,?_,Equiv.swap_apply_left _ _⟩
  · rw [Equiv.trans_apply,wa,Equiv.swap_apply_of_ne_of_ne _ g]
    rw [← wa]
    exact w.injective.ne (by simp [core])
  · rw [Equiv.trans_apply,wb,Equiv.swap_apply_of_ne_of_ne _ u]
    rw [← wb]
    exact w.injective.ne (by simp [core])

theorem perm_spec (f : Frame k d e) (i : Fin d) :
    ∃ σ : Equiv.Perm (Role k), σ (core 0) = leaf f i false ∧
      σ (core 1) = leaf f i true ∧ σ (core 2) = hub f := by
  apply triple_perm <;> simp [leaf,hub]

def arm (f : Frame k d e) (i : Fin d) := Classical.choose (perm_spec f i)

theorem arm_left (f : Frame k d e) (i : Fin d) :
    arm f i (core 0) = leaf f i false := (Classical.choose_spec (perm_spec f i)).1

theorem arm_right (f : Frame k d e) (i : Fin d) :
    arm f i (core 1) = leaf f i true := (Classical.choose_spec (perm_spec f i)).2.1

theorem arm_hub (f : Frame k d e) (i : Fin d) :
    arm f i (core 2) = hub f := (Classical.choose_spec (perm_spec f i)).2.2

def sites (f : Frame k d e) (i : Fin d) (loc : Role k ≃ Fin r) :=
  (arm f i).trans loc

def line (f : Frame k d e) (i : Fin d) (u : Fin l → Role k → J)
    (n : Fin l) (a : Role k) := u n (arm f i a)

theorem line_good (f : Frame k d e) (i : Fin d) {u : Fin l → Role k → J}
    (hu : GoodIDs u) : GoodIDs (line f i u) := fun a => hu (arm f i a)

end FormalResearch.Discrete.Tight.Star
