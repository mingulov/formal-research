import FormalResearch.Discrete.PackedPrice

/-!
# Accounting for all scalar constraints

There are s hub spokes and two charges per leaf pair. Together
they account for exactly s squared scalar return freedoms.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable [Fintype J] (f : LayoutOf k s) (loc : Role k ≃ Fin r)
  {u : Fin (m+2) → Role k → J} {p : Law Trice}

theorem lights_bound (hu : LocallyClean u) (hp : Tuned m p) :
    3^count s * (lightLaw s J p).mass (AllReturn f loc u) ≤ clockFactor^count s := by
  let ev (g : Pair s) (B : TripleTable J) := ∑ t, B (keys f loc u g t) = 0
  unfold lightLaw AllReturn
  rw [block_mass _ ev]
  have z (g : Pair s) : (signals J p).mass (ev g) =
      (block (fun _ : Fin 3 × Fin (m+2) => p)).mass (fun x => ∑ i, x i = 0) :=
    near_signal_return (positions f loc g) (clean_reindex f u g hu) p
  simp only [z,prod_const,card_univ,count,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Law.mass_nonneg _ _)) hp _

theorem scalar_bound (hu : LocallyClean u) (hp : Tuned m p) :
    3^(s*s) * (halfLaw s J p).mass (Passed f loc u) ≤ clockFactor^count s := by
  rw [pass_factor loc f (by omega) hu,← total_slots,pow_add,
    two_mul,pow_add]
  refine le_trans (le_of_eq ?_) (lights_bound f loc hu hp)
  field_simp

abbrev Batch (s : ℕ) (J : Type) := Half s J × Half s J

def batchLaw (s : ℕ) (J : Type) [Fintype J] (p : Law Trice) : Law (Batch s J) :=
  (halfLaw s J p).independent (halfLaw s J p)

def Both (f : LayoutOf k s) (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J)
    (b : Batch s J) := Passed f loc u b.1 ∧ Passed f loc u b.2

theorem batch_bound (hu : LocallyClean u) (hp : Tuned m p) :
    9^(s*s) * (batchLaw s J p).mass (Both f loc u) ≤ clockFactor^(2*count s) := by
  let a := halfLaw s J p
  have b : (batchLaw s J p).mass (Both f loc u) =
      a.mass (Passed f loc u) * a.mass (Passed f loc u) :=
    price_chain a a (Passed f loc u) (fun _ => Passed f loc u) (fun _ => rfl)
  rw [b,show (9:ℝ) = 3^2 by norm_num,← pow_mul,Nat.mul_comm 2 (s*s),pow_mul,
    Nat.mul_comm 2 (count s),pow_mul clockFactor,
    ← sq (a.mass _),← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (Law.mass_nonneg _ _))
    (scalar_bound f loc hu hp) _

end FormalResearch.Discrete.Tight.Packed
