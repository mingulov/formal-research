import FormalResearch.Discrete.StarRoles

/-!
# Only two leaf equations are needed per clock

A triangle has three roles. Its two leaf differences already force
all three mask differences and the trigger obstruction; the common
hub will not need its own equation for any of the clocks.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

abbrev Triple (α : Type) := α × α × α
abbrev Pairing (α : Type) := α × α
abbrev Rule (k : ℕ) (J : Type) := (Role k → J) → Duo

variable [NeZero l] {loc : Role k ≃ Fin r} {u : Fin l → Role k → J}

def turn (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (a : Role k) (t : Rule k J) :=
  (∑ i, t (seen loc u ((loc a).val+1) i)) - ∑ i, t (seen loc u (loc a).val i)

theorem turn_zero {Y : Phases l r} {t : Rule k J} (h : Consistent loc u t Y) (a : Role k) :
    turn loc u a t = 0 := by
  apply sub_eq_zero.mpr
  exact (h.total ((loc a).val+1) (loc a).isLt).trans
    (h.total (loc a).val (loc a).isLt.le).symm

theorem turn_add (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (a : Role k) (t z : Rule k J) :
    turn loc u a (t+z) = turn loc u a t + turn loc u a z := by
  simp only [turn,Pi.add_apply,sum_add_distrib]
  abel

theorem turn_sum {α : Type} [Fintype α] (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (a : Role k) (t : α → Rule k J) :
    turn loc u a (∑ j, t j) = ∑ j, turn loc u a (t j) := by
  simp only [turn,Finset.sum_apply,← sum_sub_distrib]
  rw [sum_comm]

def read (B : TripleTable J) (M : Triple (PairTable J)) : Rule k J :=
  response B (M.1,M.2.1,M.2.2,0,0)

theorem turn_read (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (a : Role k) (B : TripleTable J) (M : Triple (PairTable J)) :
    turn loc u a (read B M) = changes loc u B (M.1,M.2.1,M.2.2,0,0) a := by
  apply Prod.ext <;> simp only [turn,changes,read,stepDiff,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_sum,Prod.snd_sum]

def result (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (M : Triple (PairTable J)) :
    Triple Trice :=
  (pairDiff loc u (core 0) (core 1) M.1,
   pairDiff loc u (core 0) (core 2) M.2.1,
   pairDiff loc u (core 1) (core 2) M.2.2)

def needed (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (B : TripleTable J) :
    Triple Trice :=
  (stepDiff loc (core 0) (readTrigger loc u B),
   -stepDiff loc (core 0) (readTrigger loc u B),
   -stepDiff loc (core 1) (readTrigger loc u B))

theorem leaf_forces {B : TripleTable J} {M : Triple (PairTable J)}
    (h : turn loc u (core 0) (read B M) = 0) (g : turn loc u (core 1) (read B M) = 0) :
    result loc u M = needed loc u B ∧ ∑ t, B (triggerKey loc u t) = 0 := by
  have z (a b : Role k) : stepDiff loc (core 0) (readPair loc u a b 0) = 0 := by
    simp [stepDiff,readPair]
  rw [turn_read,decompose,pair_other (a:=core 1) (b:=core 2) loc u
    (by simp [core]) (by simp [core])] at h
  simp only [Pi.zero_apply,z,sum_const_zero,add_zero] at h
  rw [turn_read,core_one_changes] at g
  obtain ⟨a,b,c,agree⟩ := solve_clock h g
  exact ⟨Prod.ext a (Prod.ext b c),sum_triggers loc u B agree⟩

end FormalResearch.Discrete.Tight.Star
