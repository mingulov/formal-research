import FormalResearch.Quantum.LowerFiveTests
import FormalResearch.Quantum.LowerBSC

/-!
# The binary symmetric witnesses

For any entropy between zero and log two, choose the crossover
from the proved inverse. Both normalized states are diagonal.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem price_from_balanced {r : ℝ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (k : Balanced (P+Q) (P-Q) r) :
    price P Q = h r := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 5 hp hq
  obtain ⟨eq,u₀,w₀⟩ := (balanced_iff a b c d).mp ((original_balanced hp hq).mpr k)
  rw [price_eq hp hq tp,five,← eq,u₀,w₀,total_w hp hq tp,h]
  ring

theorem pick_h {x : ℝ} (a : 0 ≤ x) : pick (h x) = x := by
  rw [pick,h,show (4+(1+10*x+5*x^2))/5 = (1+x)^2 by ring,Real.sqrt_sq (by positivity)]
  ring

theorem bsc_model {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) :
    let P := half (bsc₀ r)
    let Q := half (bsc₁ r)
    entropy 5 (cq P Q) = bin r ∧ ClassicalShape P Q := by
  have t := bsc_fair a b
  have e := price_from_balanced t.hp t.hq t.tr (bsc_shape r)
  dsimp only
  rw [price_entropy,e,bin_price,ClassicalShape,e,pick_h (sq_nonneg _)]
  exact ⟨rfl,bsc_shape r⟩

theorem bsc_exists {H : ℝ} (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), Fair P Q ∧ entropy 5 (cq (half P) (half Q)) = H ∧
      ClassicalShape (half P) (half Q) := by
  obtain ⟨l,r,h⟩ := bin_inv a b
  exact ⟨bsc₀ (inv H),bsc₁ (inv H),bsc_fair l r,(bsc_model l r).1.trans h,
    (bsc_model l r).2⟩

end FormalResearch.Quantum.Renyi.Lower.Five
