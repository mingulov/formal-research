import FormalResearch.Quantum.LowerFivePureState
import FormalResearch.Quantum.LowerFiveBSC

/-!
# The pure-state witnesses at every entropy

The overlap is chosen through the complementary binary entropy,
not by using the same crossover as the lower-entropy branch.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {a b r : ℝ}

theorem psc_profile (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a^5+b^5 = 1) :
    let P := half (psc₀ a b)
    let Q := half (psc₁ a b)
    price P Q = (a+b)^5 ∧ spread P Q = a*b*(a+b)*(a-b)^2 ∧ residue P Q = 0 := by
  obtain ⟨ta,c,cc,bc⟩ := psc_coordinates ha hb
  obtain ⟨l,m,n⟩ := psc_moments cc
  have t := psc_fair ha hb s
  dsimp only
  rw [price_eq t.hp t.hq t.tr,five,spread,residue,ta,bc,l,m,n]
  exact ⟨by linarith,by ring,sub_self _⟩

theorem psc_shape (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a^5+b^5 = 1) :
    DualShape (half (psc₀ a b)) (half (psc₁ a b)) := by
  obtain ⟨pr,di,re⟩ := psc_profile ha hb s
  have t := psc_fair ha hb s
  have p : 0 < (a+b)^5 := by
    rw [← pr]
    linarith [(price_feasible t.hp t.hq t.tr).low]
  have u : a+b ≠ 0 := by intro l; rw [l] at p; norm_num at p
  have e : 16/(a+b)^5 = h (((a-b)/(a+b))^2) := by
    unfold h
    field_simp
    linarith
  rw [← dual_shape t.hp t.hq t.tr,Pure,pr,di,re,e,pick_h (sq_nonneg _)]
  refine ⟨rfl,?_⟩
  unfold width
  field_simp
  ring

def factor (r : ℝ) := (1/(r^5+(1-r)^5))^((1:ℝ)/5)
def firstAmp (r : ℝ) := factor r*(1-r)
def secondAmp (r : ℝ) := factor r*r

theorem factor_norm (a : 0 ≤ r) (b : r ≤ 1/2) : factor r^5 * (r^5+(1-r)^5) = 1 := by
  have t : 0 < 1-r := by linarith
  have k : 0 < r^5+(1-r)^5 := by positivity
  rw [factor,← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/5*↑(5:ℕ) = 1 by norm_num,
    Real.rpow_one]
  field_simp

theorem amps (a : 0 ≤ r) (b : r ≤ 1/2) :
    0 ≤ firstAmp r ∧ 0 ≤ secondAmp r ∧ firstAmp r^5+secondAmp r^5 = 1 := by
  have t : 0 < 1-r := by linarith
  have k : 0 ≤ factor r := by unfold factor; positivity
  unfold firstAmp secondAmp
  exact ⟨by positivity,by positivity,by linarith [factor_norm a b]⟩

theorem psc_model (l : 0 ≤ r) (u : r ≤ 1/2) :
    let P := half (psc₀ (firstAmp r) (secondAmp r))
    let Q := half (psc₁ (firstAmp r) (secondAmp r))
    entropy 5 (cq P Q) = log 2-bin r ∧ DualShape P Q := by
  obtain ⟨a,b,c⟩ := amps l u
  have k := factor_norm l u
  have hx : 0 < h ((1-2*r)^2) := h_pos (sq_nonneg _)
  have he : (firstAmp r+secondAmp r)^5 = 16/h ((1-2*r)^2) := by
    rw [eq_div_iff hx.ne',firstAmp,secondAmp,h]
    linarith
  dsimp only
  rw [price_entropy,(psc_profile a b c).1,he,eval_dual hx,bin_price]
  exact ⟨rfl,psc_shape a b c⟩

theorem psc_exists {H : ℝ} (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), Fair P Q ∧ entropy 5 (cq (half P) (half Q)) = H ∧
      DualShape (half P) (half Q) := by
  obtain ⟨l,r,h⟩ := bin_inv (sub_nonneg.mpr b) (sub_le_self (log 2) a)
  obtain ⟨al,ar,norm⟩ := amps l r
  exact ⟨_,_,psc_fair al ar norm,(psc_model l r).1.trans (by rw [h]; ring),(psc_model l r).2⟩

end FormalResearch.Quantum.Renyi.Lower.Five
