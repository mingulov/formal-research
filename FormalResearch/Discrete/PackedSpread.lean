import FormalResearch.Discrete.PackedField

/-!
# Vector-valued table entries

Each table entry is one vector draw. Coordinates within the draw
can be arbitrarily correlated; independence applies only between
physical keys and between leaf pairs.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


abbrev Rays (s t : ℕ) (J : Type) := Pair s → J × J × J → Signal t

def project (B : Rays s t J) (i : Fin t) : Lights s J := fun g j => B g j i

def raysLaw (s : ℕ) (J : Type) [Fintype J] (p : Law (Signal t)) : Law (Rays s t J) :=
  block (fun _ : Pair s => block (fun _ : J × J × J => p))

variable (f : LayoutOf k s) (loc : Role k ≃ Fin r) {u : Fin (m+2) → Role k → J}

def ZeroSums (f : LayoutOf k s) (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J)
    (B : Rays s t J) := ∀ g, ∑ z, B g (keys f loc u g z) = 0

theorem projected_returns (B : Rays s t J) :
    ZeroSums f loc u B ↔ ∀ i, AllReturn f loc u (project B i) := by
  constructor
  · intro h i g
    simpa only [Finset.sum_apply,Pi.zero_apply,project] using congrFun (h g) i
  intro h g
  funext i
  rw [Finset.sum_apply,Pi.zero_apply]
  exact h i g

theorem joint_price [Fintype J] (hu : LocallyClean u) (p : Law (Signal t)) :
    ((3:ℝ)^t)^count s * (raysLaw s J p).mass (ZeroSums f loc u) = volume (m+2) p ^ count s := by
  let ev (g : Pair s) (B : J × J × J → Signal t) := ∑ z, B (keys f loc u g z) = 0
  let D := block (fun _ : J × J × J => p)
  let A (x : Fin 3 × Fin (m+2) → Signal t) := ∑ i, x i = 0
  have z (g : Pair s) : D.mass (ev g) = (block (fun _ : Fin 3 × Fin (m+2) => p)).mass A := by
    have H := D.mass_map (fun x i => x (keys f loc u g i)) A
    have inj : Function.Injective (keys f loc u g) :=
      near_trigger_distinct (positions f loc g) (by omega) (clean_reindex f u g hu)
    rw [show D = block (fun _ : J × J × J => p) from rfl,block_restrict p _ inj] at H
    exact H.symm
  unfold raysLaw ZeroSums
  rw [block_mass _ ev]
  change ((3:ℝ)^t)^count s * (∏ g, D.mass (ev g)) = _
  simp only [z,prod_const,card_univ,← mul_pow,count]
  rfl

theorem volume_nonneg (l : ℕ) (p : Law (Signal t)) : 0 ≤ volume l p :=
  mul_nonneg (by positivity) (Law.mass_nonneg _ _)

end FormalResearch.Discrete.Tight.Packed
