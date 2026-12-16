import FormalResearch.Discrete.TightProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# One ternary obstruction

A direct Fourier calculation for the total trigger count. Only the
three-element additive group is used. Expectations are finite sums
over explicitly normalized laws.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

abbrev Trice := ZMod 3

def thirdRoot := Complex.exp (((2*π/3:ℝ):ℂ)*Complex.I)

theorem thirdRoot_cube : thirdRoot^3 = 1 := by
  rw [thirdRoot,← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

theorem thirdRoot_re : thirdRoot.re = -(1/2) := by
  rw [thirdRoot,Complex.exp_ofReal_mul_I_re,show 2*π/3 = π-π/3 by ring,
    Real.cos_pi_sub,Real.cos_pi_div_three]

theorem thirdRoot_im : thirdRoot.im = √3/2 := by
  rw [thirdRoot,Complex.exp_ofReal_mul_I_im,show 2*π/3 = π-π/3 by ring,
    Real.sin_pi_sub,Real.sin_pi_div_three]

def phaseChar (z : Trice) := thirdRoot^z.val

theorem phaseChar_add (a b : Trice) : phaseChar (a+b) = phaseChar a * phaseChar b := by
  unfold phaseChar
  rw [ZMod.val_add,← pow_eq_pow_mod _ thirdRoot_cube,pow_add]

theorem phaseChar_sum {ι : Type} (s : Finset ι) (x : ι → Trice) :
    phaseChar (∑ i ∈ s, x i) = ∏ i ∈ s, phaseChar (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [phaseChar]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,phaseChar_add,ih]

theorem phaseChar_test (z : Trice) [Decidable (z = 0)] :
    3*(if z = 0 then (1:ℝ) else 0) = 1+2*(phaseChar z).re := by
  by_cases h : z = 0
  · simp [h,phaseChar]; norm_num
  have hn := mt (ZMod.val_eq_zero z).mp h
  have v : z.val < 3 := ZMod.val_lt z
  rw [if_neg h,phaseChar]
  rcases (show z.val = 1 ∨ z.val = 2 by omega) with e|e
  · rw [e,pow_one,thirdRoot_re]; norm_num
  rw [e,pow_two,Complex.mul_re,thirdRoot_re,thirdRoot_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def moment (p : Law Trice) := ∑ x, (p.p x : ℂ)*phaseChar x

theorem moment_prod (ι : Type) [Fintype ι] [DecidableEq ι] (p : Law Trice) :
    (∑ x : ι → Trice, ((block (fun _ : ι => p)).p x : ℂ)*phaseChar (∑ i, x i)) =
      moment p ^ Fintype.card ι := by
  rw [← card_univ,← prod_const]
  unfold moment
  rw [Fintype.prod_sum (κ:=fun _ : ι => Trice) (fun _ x => (p.p x:ℂ)*phaseChar x)]
  apply sum_congr rfl
  intro x _
  simp only [block,Complex.ofReal_prod,phaseChar_sum,prod_mul_distrib]

theorem clock_formula (ι : Type) [Fintype ι] [DecidableEq ι] (p : Law Trice) :
    3*(block (fun _ : ι => p)).mass (fun x => ∑ i, x i = 0) =
      1+2*(moment p ^ Fintype.card ι).re := by
  let q := block (fun _ : ι => p)
  rw [← moment_prod,Complex.re_sum]
  conv_rhs => lhs; rw [← q.total]
  rw [Law.mass,Law.av,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [mul_left_comm,phaseChar_test,Complex.re_ofReal_mul]
  ring

def trigger (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : Law Trice where
  p z := (if z = 0 then 1-t else 0) + (if z = 1 then t else 0)
  nn _ := add_nonneg (by split <;> linarith) (by split <;> linarith)
  total := by rw [sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq']; ring

theorem trigger_moment (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    moment (trigger t lo hi) = 1-(t:ℂ)+(t:ℂ)*thirdRoot := by
  simp [moment,trigger,add_mul,apply_ite Complex.ofReal,ite_mul,sum_add_distrib,phaseChar,ZMod.val_one]

end FormalResearch.Discrete.Tight
