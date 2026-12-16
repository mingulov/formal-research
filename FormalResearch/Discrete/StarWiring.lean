import FormalResearch.Discrete.StarLocal

/-!
# Adding many clocks to just one phase pair

Changing one leaf does not affect any other clock. Extra roles
are neutralized by independent masks to the common hub.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

abbrev Beacons (d : ℕ) (J : Type) := Fin d → TripleTable J
abbrev Bank (d e : ℕ) (α : Type) :=
  (Fin d → Triple α) × (Fin e → Pairing α)

def wing (f : Frame k d e) (j : Fin d) (B : TripleTable J)
    (M : Triple (PairTable J)) : Rule k J :=
  fun x => read B M (fun a => x (arm f j a))

def bridge (f : Frame k d e) (j : Fin e) (M : Pairing (PairTable J)) : Rule k J :=
  fun x => (M.1 (x (spare f j),x (hub f)),M.2 (x (spare f j),x (hub f)))

def joint (f : Frame k d e) (B : Beacons d J) (M : Bank d e (PairTable J)) : Rule k J :=
  (∑ j, wing f j (B j) (M.1 j)) + ∑ j, bridge f j (M.2 j)

variable [NeZero l] {a : Role k} (f : Frame k d e) (loc : Role k ≃ Fin r)
  (u : Fin l → Role k → J)

theorem wing_turn (j : Fin d) (z : Role k) (B : TripleTable J) (M : Triple (PairTable J)) :
    turn loc u (arm f j z) (wing f j B M) =
      turn (sites f j loc) (line f j u) z (read B M) := rfl

theorem wing_off (j : Fin d) (n₀ : a ≠ leaf f j false) (n₁ : a ≠ leaf f j true)
    (n₂ : a ≠ hub f) (B : TripleTable J) (M : Triple (PairTable J)) :
    turn loc u a (wing f j B M) = 0 := by
  simp only [turn,wing,read,response,triple,arm_left,arm_right,arm_hub,Pi.zero_apply,
    sum_const_zero,seen_other loc u n₀,seen_other loc u n₁,seen_other loc u n₂,sub_self]

theorem bridge_off (j : Fin e) (n₀ : a ≠ spare f j) (n₁ : a ≠ hub f)
    (M : Pairing (PairTable J)) : turn loc u a (bridge f j M) = 0 := by
  simp only [turn,bridge,seen_other loc u n₀,seen_other loc u n₁,sub_self]

def link (j : Fin e) (M : Pairing (PairTable J)) : Duo :=
  (pairDiff loc u (spare f j) (hub f) M.1,pairDiff loc u (spare f j) (hub f) M.2)

theorem bridge_turn (j : Fin e) (M : Pairing (PairTable J)) :
    turn loc u (spare f j) (bridge f j M) = link f loc u j M := by
  apply Prod.ext <;> simp only [link,pairDiff,turn,bridge,stepDiff,readPair,Prod.fst_sub,
    Prod.snd_sub,Prod.fst_sum,Prod.snd_sum]

theorem joint_leaf (B : Beacons d J) (M : Bank d e (PairTable J)) (j : Fin d) (b : Bool) :
    turn loc u (leaf f j b) (joint f B M) =
      turn loc u (leaf f j b) (wing f j (B j) (M.1 j)) := by
  rw [joint,turn_add,turn_sum,turn_sum]
  have z (i : Fin e) := bridge_off (a:=leaf f j b) f loc u i
    (by simp [leaf,spare]) (by simp [leaf,hub]) (M.2 i)
  simp only [z,sum_const_zero,add_zero]
  apply sum_eq_single_of_mem j (mem_univ _)
  intro i _ ne
  exact wing_off f loc u i (by simp [leaf,Ne.symm ne]) (by simp [leaf,Ne.symm ne])
    (by simp [leaf,hub]) _ _

theorem joint_spare (B : Beacons d J) (M : Bank d e (PairTable J)) (j : Fin e) :
    turn loc u (spare f j) (joint f B M) = link f loc u j (M.2 j) := by
  rw [joint,turn_add,turn_sum,turn_sum]
  have z (i : Fin d) := wing_off (a:=spare f j) f loc u i
    (by simp [leaf,spare]) (by simp [leaf,spare]) (by simp [spare,hub]) (B i) (M.1 i)
  simp only [z,sum_const_zero,zero_add]
  rw [sum_eq_single_of_mem j (mem_univ _),bridge_turn]
  intro i _ ne
  exact bridge_off f loc u i (by simp [spare,Ne.symm ne]) (by simp [spare,hub]) _

end FormalResearch.Discrete.Tight.Star
