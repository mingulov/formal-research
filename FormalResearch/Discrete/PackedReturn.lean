import FormalResearch.Discrete.PackedOff

/-!
# All trigger returns and both mask targets

The off-diagonal condition is the existing three-role trigger
identity. Only then charge the independent diagonal spoke masks.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable [NeZero l] (f : LayoutOf k s) (loc : Role k ≃ Fin r)
  (u : Fin l → Role k → J)

def positions (g : Pair s) := (basis f g).trans loc

def reindex (g : Pair s) (i : Fin l) (a : Role k) := u i (basis f g a)

theorem clean_reindex (g : Pair s) (hu : LocallyClean u) : LocallyClean (reindex f u g) :=
  fun _ _ h => hu _ _ ((basis f g).injective.ne h)

def keys (g : Pair s) := triggerKey (positions f loc g) (reindex f u g)

def AllReturn (B : Lights s J) := ∀ g, ∑ z, B g (keys f loc u g z) = 0

theorem delta_pulse (g : Pair s) (a : Role k) (B : TripleTable J) :
    delta loc u (basis f g a) (pulse f g B) = stepDiff (positions f loc g) a
      (readTrigger (positions f loc g) (reindex f u g) B) := by
  unfold pulse
  rw [← basis_lo,← basis_hi,← basis_hub]
  rfl

theorem return_forced {B : Lights s J} {M : Covers s J} {N : Spokes s J}
    (h : Silent f loc u B M N) : AllReturn f loc u B := by
  intro g
  apply sum_triggers
  rw [← delta_pulse,← delta_pulse,basis_lo,basis_hi]
  exact (force_pair f loc u h g).2

def rays (N : Spokes s J) (i : Fin s) := pairDiff loc u (atLeaf f i) (center f) (N i)

def wanted (B : Lights s J) (g : Pair s) := -variation f loc u B g (lo g)
def owed (B : Lights s J) (M : Covers s J) (i : Fin s) :=
  -delta loc u (atLeaf f i) (loadRow f B M i)

theorem force_all {B : Lights s J} {M : Covers s J} {N : Spokes s J}
    (h : Silent f loc u B M N) :
    AllReturn f loc u B ∧ differences f loc u M = wanted f loc u B ∧
      rays f loc u N = owed f loc u B M := by
  refine ⟨return_forced f loc u h,funext (fun g => (force_pair f loc u h g).1),?_⟩
  funext i
  have z := h i i
  rw [row,delta_add] at z
  exact eq_neg_of_add_eq_zero_left z

end FormalResearch.Discrete.Tight.Packed
