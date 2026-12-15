import FormalResearch.Quantum.LowerMatrix

/-!
# The binary symmetric witnesses

For any entropy between zero and log two, choose the crossover
from the proved inverse. Both normalized states are diagonal.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem price_from_balanced {x : ℝ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (k : Balanced (P+Q) (P-Q) x) :
    price P Q = h x := by
  obtain ⟨a,b,_,_⟩ := coordinate_psd 4 hp hq
  obtain ⟨eq,u₀,w₀⟩ := (balanced_iff a.isHermitian b).mp ((original_balanced hp hq).mpr k)
  rw [price_eq hp hq tp,moment,← eq,u₀,w₀,total_w hp hq tp,h]
  ring

theorem pick_h {x : ℝ} (a : 0 ≤ x) : pick (h x) = x := by
  rw [pick,h,show 8+(1+6*x+x^2) = (3+x)^2 by ring,Real.sqrt_sq (by positivity)]
  ring

def bsc₀ (r : ℝ) := mat (1-r) 0 0 r
def bsc₁ (r : ℝ) := mat r 0 0 (1-r)

theorem bsc_fair {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) : Fair (bsc₀ r) (bsc₁ r) := by
  exact ⟨mat_psd (by linarith) a,mat_psd a (by linarith),
    by rw [bsc₀,mat_trace,sub_add_cancel,Complex.ofReal_one],
    by rw [bsc₁,mat_trace,add_sub_cancel,Complex.ofReal_one]⟩

theorem bsc_shape (r : ℝ) :
    let P := half (bsc₀ r)
    let Q := half (bsc₁ r)
    Balanced (P+Q) (P-Q) ((1-2*r)^2) := by
  dsimp only [half,bsc₀,bsc₁]
  constructor
  · rw [Commute,SemiconjBy]
    simp only [mat_smul,mat_add,mat_sub,mat_mul]
    congr 1 <;> ring
  · simp only [sq,mat_smul,mat_add,mat_sub,mat_mul]
    congr 1 <;> ring

theorem bsc_model {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) :
    let P := half (bsc₀ r)
    let Q := half (bsc₁ r)
    entropy 4 (cq P Q) = bin r ∧ ClassicalShape P Q := by
  have t := bsc_fair a b
  have e := price_from_balanced t.hp t.hq t.tr (bsc_shape r)
  dsimp only
  rw [price_entropy,e,bin_price,ClassicalShape,e,pick_h (sq_nonneg _)]
  exact ⟨rfl,bsc_shape r⟩

theorem bsc_exists {H : ℝ} (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), Fair P Q ∧ entropy 4 (cq (half P) (half Q)) = H ∧
      ClassicalShape (half P) (half Q) := by
  obtain ⟨l,r,h⟩ := bin_inv a b
  exact ⟨bsc₀ (inv H),bsc₁ (inv H),bsc_fair l r,(bsc_model l r).1.trans h,
    (bsc_model l r).2⟩

end FormalResearch.Quantum.Renyi.Lower
