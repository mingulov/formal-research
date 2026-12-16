import FormalResearch.Discrete.PackedSpread

/-!
# The cost of vector masks

Condition first on all vector triggers. The mask law still factors
across coordinates. The two independent banks square this price.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


abbrev PairMasks (s : ℕ) (J : Type) := Covers s J × Spokes s J
abbrev VectorHalf (s t : ℕ) (J : Type) := Rays s t J × (Fin t → PairMasks s J)

def splitLayer (X : VectorHalf s t J) (i : Fin t) : Half s J := (project X.1 i,X.2 i)

def bundleLaw (s : ℕ) (J : Type) [Fintype J] (p : Law (Signal t)) : Law (VectorHalf s t J) :=
  (raysLaw s J p).independent
    (block (fun _ : Fin t => (uniform (Covers s J)).independent (uniform (Spokes s J))))

variable (f : LayoutOf k s) (loc : Role k ≃ Fin r) {u : Fin (m+2) → Role k → J}

def Cleared (f : LayoutOf k s) (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J)
    (X : VectorHalf s t J) := ∀ i, Passed f loc u (splitLayer X i)

variable [Fintype J] (hu : LocallyClean u) (p : Law (Signal t))

include hu in
theorem clearance :
    (bundleLaw s J p).mass (Cleared f loc u) =
      (((3:ℝ)^s)⁻¹ * (3^count s)⁻¹)^t * (raysLaw s J p).mass (ZeroSums f loc u) := by
  let L := (uniform (Covers s J)).independent (uniform (Spokes s J))
  let T (B : Rays s t J) (i : Fin t) (z : PairMasks s J) :=
    differences f loc u z.1 = wanted f loc u (project B i) ∧
      rays f loc u z.2 = owed f loc u (project B i) z.1
  have E : (Cleared f loc u : VectorHalf s t J → Prop) =
      fun z => ZeroSums f loc u z.1 ∧ ∀ i, T z.1 i (z.2 i) := by
    funext z
    simp only [Cleared,Passed,splitLayer,T,projected_returns,forall_and]
  rw [E]
  refine price_chain (raysLaw s J p) (block fun _ : Fin t => L) (ZeroSums f loc u)
    (fun B M => ∀ i, T B i (M i)) ?_
  intro B
  rw [block_mass _ (T B)]
  have z (i : Fin t) : L.mass (T B i) = ((3:ℝ)^s)⁻¹ * (3^count s)⁻¹ :=
    mask_given loc f (by omega) hu (project B i)
  simp only [z,prod_const,card_univ,Fintype.card_fin]

include hu in
theorem joint_half_price :
    (3:ℝ)^(s*s*t) * (bundleLaw s J p).mass (Cleared f loc u) = volume (m+2) p ^ count s := by
  rw [clearance f loc hu p,← joint_price f loc hu p,← total_slots,pow_mul,pow_add,
    two_mul,pow_add,mul_pow,mul_pow,mul_pow,inv_pow,inv_pow,← pow_mul (3:ℝ) t,
    Nat.mul_comm t,pow_mul]
  field_simp

abbrev VectorBatch (s t : ℕ) (J : Type) := VectorHalf s t J × VectorHalf s t J

def bothLaw (s : ℕ) (J : Type) [Fintype J] (p : Law (Signal t)) : Law (VectorBatch s t J) :=
  (bundleLaw s J p).independent (bundleLaw s J p)

def DoubleClear (f : LayoutOf k s) (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J)
    (x : VectorBatch s t J) := Cleared f loc u x.1 ∧ Cleared f loc u x.2

include hu in
theorem joint_price_two :
    (9:ℝ)^(s*s*t) * (bothLaw s J p).mass (DoubleClear f loc u) =
      volume (m+2) p ^ (2*count s) := by
  let a := bundleLaw s J p
  have e : (bothLaw s J p).mass (DoubleClear f loc u) =
      a.mass (Cleared f loc u) * a.mass (Cleared f loc u) :=
    price_chain a a (Cleared f loc u) (fun _ => Cleared f loc u) (fun _ => rfl)
  rw [e,show (9:ℝ) = 3^2 by norm_num,← pow_mul,Nat.mul_comm 2 (s*s*t),pow_mul,
    Nat.mul_comm 2 (count s),pow_mul (volume _ _),← sq (a.mass _),← mul_pow]
  exact congrArg (· ^ 2) (joint_half_price f loc hu p)

end FormalResearch.Discrete.Tight.Packed
