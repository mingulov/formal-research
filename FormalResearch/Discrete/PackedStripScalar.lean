import FormalResearch.Discrete.PackedStripBalance

/-!
# Projection to one scalar and the ternary dot product
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype K] [Fintype ι] [Algebra Trice K]
  {k s l : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_scalar (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) {f : K → Trice} (p : Grade 2 f) :
    ∀ y, ((∀ z, stripSamples x f z=0) → y=0) →
    3^s*Fintype.card K ≤ 3*3^s*stripMass (stripSamples x f) y +2*Fintype.card K := by
  intro a e
  rcases strip_radical β v m h p with w|w
  · rw [e w]
    have d : stripMass (stripSamples x f) 0=Fintype.card K := by
      simp [strip_mass,w]
    rw [d,mul_assoc]
    omega
  have y : Grade 2 (stripSamples x f) := six_charge v x m p
  have z : stripSamples x f 0=0 := by
    simp [stripSamples,v,nsmul_eq_mul,show (3:Trice)=0 by decide]
  exact strip_balance (stripSamples x f) y z w a


theorem strip_card (t : ℕ) : Fintype.card (Signal t)=3^t := by
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Trice=3 from ZMod.card _]

def stripRead {t : ℕ} (c : Signal t) : Signal t →+ Trice where
  toFun y := ∑ j, c j * y j
  map_zero' := by simp
  map_add' := by intro a b;simp only [Pi.add_apply,mul_add,sum_add_distrib]

theorem strip_read_symm {t : ℕ} (a b : Signal t) : stripRead a b=stripRead b a := by
  change ∑ j, a j*b j=∑ j, b j*a j
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem strip_read_count {t : ℕ} (a : Signal t) :
    3 * (∑ c, stripWeight (stripRead c a) 0) = 3^t + 2*3^t*stripWeight a 0 := by
  by_cases d : a=0
  · simp [d,stripWeight]
    omega
  obtain ⟨i,h⟩ : ∃ i, a i≠0 := by by_contra! p;exact d (funext p)
  have g : stripRead a (Pi.single i 1)≠0 := by
    change ∑ j, a j*((Pi.single i 1 : Signal t) j)≠0
    simp [Pi.single_apply,h]
  have e := defect_affine_count (stripRead a) (Pi.single i 1) g
    (fun x => map_add (stripRead a) x _)
  rw [strip_card] at e
  simp only [stripWeight,if_neg d,mul_zero,add_zero]
  refine Eq.trans ?_ e
  congr 1
  exact sum_congr rfl fun c _ => by rw [strip_read_symm]

end FormalResearch.Discrete.Tight.Packed
