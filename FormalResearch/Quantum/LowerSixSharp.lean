import FormalResearch.Quantum.LowerSixExact
import FormalResearch.Quantum.LowerBSC

/-!
# The exact mixed-input minimum over the whole entropy square

Constrain one pair of branches to commute. Even if the other
register can be quantum and of arbitrary finite dimension, the
symmetric binary channels attain the minimum at every input pair.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def output (P Q : Sq ι) (R S : Sq κ) :=
  entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))

theorem price_from_balanced {r : ℝ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) (k : Balanced (P+Q) (P-Q) r) :
    price P Q = h r := by
  obtain ⟨i,j,l⟩ := moments_of_balanced (total_norm 6 (by decide) hp hq tp)
    ((original_balanced hp hq).mpr k)
  rw [price_eq hp hq tp,aggregate,i,j,l,h]
  ring

theorem bsc_model {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) :
    let P := half (bsc₀ r)
    let Q := half (bsc₁ r)
    entropy 6 (cq P Q) = bin r ∧ ClassicalShape P Q := by
  have t := bsc_fair a b
  have e := price_from_balanced t.hp t.hq t.tr (bsc_shape r)
  dsimp only
  rw [price_entropy,e,bin_price,ClassicalShape,e,pick_h (sq_nonneg _) (by nlinarith)]
  exact ⟨rfl,bsc_shape r⟩

theorem bsc_exists {H : ℝ} (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), Fair P Q ∧ Commute P Q ∧ entropy 6 (cq (half P) (half Q)) = H ∧
      ClassicalShape (half P) (half Q) := by
  obtain ⟨l,r,h⟩ := bin_inv a b
  refine ⟨bsc₀ (inv H),bsc₁ (inv H),bsc_fair l r,?_,(bsc_model l r).1.trans h,
    (bsc_model l r).2⟩
  rw [Commute,SemiconjBy,bsc₀,bsc₁,mat_mul,mat_mul]
  congr 1 <;> ring

theorem hgt_V5_six_mixed_minimum {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧ Commute P Q ∧ Commute R S ∧
      entropy 6 (cq (half P) (half Q)) = H ∧ entropy 6 (cq (half R) (half S)) = G ∧
      output (half P) (half Q) (half R) (half S) = bin (conv (inv H) (inv G)) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), A.PosSemidef → B.PosSemidef → (A+B).trace = 1 →
        C.PosSemidef → D.PosSemidef → (C+D).trace = 1 →
        (Commute A B ∨ Commute C D) →
        entropy 6 (cq A B) = H → entropy 6 (cq C D) = G →
        output (half P) (half Q) (half R) (half S) ≤ output A B C D := by
  obtain ⟨P,Q,u,p,a,c⟩ := bsc_exists ha hb
  obtain ⟨R,S,v,q,b,d⟩ := bsc_exists ga gb
  have z : output (half P) (half Q) (half R) (half S) = bin (conv (inv H) (inv G)) := by
    rw [← a,← b]
    exact (matrix_rigidity u.hp u.hq u.tr v.hp v.hq v.tr
      (Or.inl ((p.smul_left _).smul_right _))).mpr (Or.inr (Or.inr ⟨c,d⟩))
  refine ⟨P,Q,R,S,u,v,p,q,a,b,z,?_⟩
  intro ι κ _ _ _ _ A B C D hp hq tp hr hs tr comm h g
  rw [z,← h,← g]
  exact direct_entropy hp hq tp hr hs tr comm


end FormalResearch.Quantum.Renyi.Lower.Six
