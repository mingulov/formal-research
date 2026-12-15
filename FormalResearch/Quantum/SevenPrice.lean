import FormalResearch.Quantum.SevenEntropy

/-!
# Both scalar branches from the joint price

The two inclusive tests are exact, with the binary inverse on [0,1/2].
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Bounds (p q r : ℝ) :=
  (1 ≤ p ∧ p ≤ 64) ∧ (1 ≤ q ∧ q ≤ 64) ∧ 1 ≤ r ∧
  (64 ≤ p*q → r ≤ h (pick p*pick q)) ∧
  (p*q ≤ 64 → r ≤ p*q*h (pick (64/p)*pick (64/q))/64)

def Statement (H G Z : ℝ) :=
  (H+G ≤ log 2 → bin (conv (inv H) (inv G)) ≤ Z) ∧
  (log 2 ≤ H+G → H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))) ≤ Z)

theorem Bounds.entropy_form {p q r : ℝ} (s : Bounds p q r) :
    Statement (evalH p) (evalH q) (evalH r) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,u,v⟩ := s
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have h₁ : 0 < p*q/64 := by positivity
  have h₂ : (0:ℝ) < 1 := by norm_num
  constructor
  · intro l
    rw [← eval_mul hp hq,← eval_one,eval_order h₁ h₂] at l
    rw [conv_inv a b c d,eval_order (h_pos
      (mul_nonneg (pick_spec a b).1 (pick_spec c d).1)) hr]
    exact u (by linarith)
  · intro l
    rw [← eval_mul hp hq,← eval_one,eval_order h₂ h₁] at l
    have ap : 1 ≤ 64/p := (le_div_iff₀ hp).mpr (by linarith)
    have bp : 64/p ≤ 64 := (div_le_iff₀ hp).mpr (by linarith)
    have aq : 1 ≤ 64/q := (le_div_iff₀ hq).mpr (by linarith)
    have bq : 64/q ≤ 64 := (div_le_iff₀ hq).mpr (by linarith)
    have hn := h_pos (mul_nonneg (pick_spec ap bp).1 (pick_spec aq bq).1)
    rw [← eval_dual hp,← eval_dual hq,conv_inv ap bp aq bq,
      ← eval_product hp hq,← eval_mul (mul_pos hp hq) hn,eval_order (by positivity) hr]
    exact v (by linarith)


end FormalResearch.Quantum.Renyi.Lower.Seven

