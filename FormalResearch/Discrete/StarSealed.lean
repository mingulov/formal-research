import FormalResearch.Discrete.StarTickets

/-!
# Chart cost at every layout

Independence is applied only to the retained stamps. No condition
on the discarded charts is used.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


def charge (r : ℕ) := (r.factorial:ℝ)^(2*r*r)

theorem charge_one (r : ℕ) : 1 ≤ charge r :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ r.factorial from Nat.factorial_pos r))

variable [NeZero l] {x : Spot l r → J}

theorem stamp_factor (x : Spot l r → J) :
    (r.factorial:ℝ)⁻¹ ^ (kept x).card ≤ tax r ^ (r*l) * charge r ^ faults J x := by
  let a := (r.factorial:ℝ)
  have pa : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ r.factorial from Nat.factorial_pos r)
  have ap : 0 < a := by linarith
  have b : a^(l*r*(r-1)) ≤ a^((kept x).card + 2*r*r*faults J x) :=
    pow_le_pow_right₀ pa (kept_size x)
  rw [pow_add] at b
  rw [tax,charge,← pow_mul,← pow_mul,inv_pow,inv_pow]
  rw [show (r-1)*(r*l) = l*r*(r-1) by ring]
  change (a^(kept x).card)⁻¹ ≤ (a^(l*r*(r-1)))⁻¹ * a^(2*r*r*faults J x)
  rw [← one_div,← one_div,div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (a^(2*r*r*faults J x))]
  exact b

theorem sealed_cost [Fintype J] (hr : r = k+3) (hl : 2 ≤ l)
    (g : Role k ≃ Fin r) (x : Spot l r → J) :
    (uniform (Atlas k J)).mass (Sealed x g) ≤ tax r ^ (r*l) * charge r ^ faults J x := by
  let f (z : ↥(kept x)) := chart ((x ∘ viewed z.val) ∘ g) (g.symm z.val.2.2)
  have b := demanded _ (ticket_inj (r:=r) (by omega) hl g x) f
  rw [Fintype.card_coe,← hr] at b
  refine le_trans ?_ (b.trans_le (stamp_factor x))
  exact Law.mass_le _ fun σ h z => (h z.val.1 z.val.2.1).2 (g.symm z.val.2.2)

end FormalResearch.Discrete.Tight.Star
