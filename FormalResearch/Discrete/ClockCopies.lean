import FormalResearch.Discrete.ClockProbability

/-!
# Shared roles and IDs, independent copies

Fix the role order and the collision-free ID assignment before
taking the product. It is the non-clock costs which will be amortized.
-/

noncomputable section
set_option synthInstance.maxSize 512
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {k r m q : ℕ} {J : Type} [Fintype J] {loc : Role k ≃ Fin r}
variable {u : Fin (m+2) → Role k → J}

abbrev Repeats (q k : ℕ) (J : Type) := Fin q → Tables k J
abbrev Codes (q l r : ℕ) := Fin q → Phases l r

def trials (q k : ℕ) (J : Type) [Fintype J] (p : Law Trice) : Law (Repeats q k J) :=
  block (fun _ : Fin q => trial k J p)

theorem repeat_bound (loc : Role k ≃ Fin r) (hu : GoodIDs u) {p : Law Trice} (hp : Tuned m p)
    (q : ℕ) :
    (trials q k J p).av (fun T => (uniform (Codes q (m+2) r)).mass
      (fun Y => ∀ t, Consistent loc u (T t) (Y t))) ≤ (clockFactor / 9^(r*(m+2)))^q := by
  let f (t : Fin q) := trialChance loc u
  have e (T : Repeats q k J) : (uniform (Codes q (m+2) r)).mass
      (fun Y => ∀ t, Consistent loc u (T t) (Y t)) = ∏ t, f t (T t) := by
    rw [← block_uniform,block_mass]
    rfl
  simp_rw [e]
  rw [trials,block_av]
  simp only [f,prod_const,card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ _ (one_copy loc hu hp)
  exact sum_nonneg fun x _ => mul_nonneg ((trial k J p).nn x) (Law.mass_nonneg _ _)

end FormalResearch.Discrete.Tight
