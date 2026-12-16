import FormalResearch.Discrete.ClockResidues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A length-independent gap in the ternary clock

Choose the one-step moment's argument to be 2π/(3M). Its M-th
power points exactly at the nontrivial cube root. The elementary
bound cos x + √3 sin x ≤ exp(√3 x) suffices for the modulus.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

def clockFactor : ℝ := 1 - exp (-(2*π/√3))

theorem clockFactor_pos : 0 < clockFactor := by
  rw [clockFactor,sub_pos,Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (by positivity)

theorem clockFactor_lt : clockFactor < 1 := sub_lt_self _ (Real.exp_pos _)

theorem find_trigger {x : ℝ} (a : 0 < x) (b : x < π/2) :
    ∃ p : Law Trice, ((cos x + √3*sin x:ℝ):ℂ)*moment p = Complex.exp ((x:ℂ)*Complex.I) := by
  have c := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith [Real.pi_pos],b⟩
  have s := Real.sin_pos_of_pos_of_lt_pi a (by linarith [Real.pi_pos])
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  let d := cos x + √3*sin x
  let t := 2*sin x/(√3*d)
  have pd : 0 < d := by unfold d; positivity
  have nz : 0 < √3*d := by positivity
  have e : √3*d = √3*cos x+3*sin x := by
    unfold d
    rw [mul_add,← mul_assoc,← pow_two,sq]
  have lo : 0 ≤ t := (div_pos (by positivity) nz).le
  have hi : t ≤ 1 := by
    rw [show t = 2*sin x/(√3*d) from rfl,div_le_one nz,e]
    linarith [show 0 < √3*cos x by positivity]
  have st : t*(√3*d) = 2*sin x := div_mul_cancel₀ _ nz.ne'
  have td : t*d*3 = 2*√3*sin x := by
    calc
      _ = t*(√3*d)*√3 := by
        conv_lhs => rhs; rw [← sq]
        ring
      _ = _ := by rw [st]; ring
  refine ⟨trigger t lo hi,?_⟩
  rw [trigger_moment]
  change (d:ℂ)*_ = _
  apply Complex.ext
  · simp only [Complex.re_ofReal_mul,Complex.add_re,Complex.sub_re,
      Complex.one_re,Complex.ofReal_re,thirdRoot_re,Complex.exp_ofReal_mul_I_re]
    linarith only [td,show d = cos x + √3*sin x from rfl]
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
      Complex.sub_im,Complex.one_im,thirdRoot_im,Complex.exp_ofReal_mul_I_im]
    linarith only [st]

theorem clock_length {M : ℕ} (hm : 2 ≤ M) :
    ∃ p : Law Trice, 1 + 2*(moment p ^ M).re ≤ clockFactor := by
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have pos : (0:ℝ) < M := by linarith
  let x := (2*π/3)/(M:ℝ)
  let d := cos x + √3*sin x
  have a : 0 < x := by unfold x; positivity
  have b : x < π/2 := by
    apply (div_lt_iff₀ pos).mpr
    nlinarith [Real.pi_pos]
  obtain ⟨p,hp⟩ := find_trigger a b
  have angle : (M:ℝ)*x = 2*π/3 := mul_div_cancel₀ _ pos.ne'
  have m : (d:ℂ)^M * moment p ^ M = thirdRoot := by
    rw [← mul_pow]
    change (↑(cos x + √3*sin x)*moment p)^M = _
    rw [hp,← Complex.exp_nat_mul,← mul_assoc,thirdRoot]
    congr 2
    exact_mod_cast angle
  have re : d^M * (moment p ^ M).re = -(1/2) := by
    rw [← thirdRoot_re,← m,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  have pd : 0 < d := add_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],b⟩)
    (mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi a (by linarith [Real.pi_pos])))
  have bound : d^M ≤ exp (2*π/√3) := by
    have e : d ≤ exp (√3*x) := by
      unfold d
      linarith [Real.cos_le_one x,Real.add_one_le_exp (√3*x),
        mul_le_mul_of_nonneg_left (Real.sin_le a.le) (show (0:ℝ) ≤ √3 by positivity)]
    have angle' : (M:ℝ)*(√3*x) = 2*π/√3 := by
      rw [mul_left_comm,angle]
      apply (eq_div_iff (by positivity : (√3 : ℝ) ≠ 0)).mpr
      calc
        _ = (√3 : ℝ)^2 * (2*π/3) := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring
    rw [← angle',Real.exp_nat_mul]
    exact pow_le_pow_left₀ pd.le e _
  refine ⟨p,?_⟩
  have v : 2*(moment p ^ M).re = -(d^M)⁻¹ := by
    rw [← one_div,← neg_div]
    exact (eq_div_iff (by positivity)).mpr (by linarith only [re])
  rw [v,clockFactor,Real.exp_neg,← sub_eq_add_neg]
  exact sub_le_sub_left (by simpa only [one_div] using
    one_div_le_one_div_of_le (by positivity) bound) _

theorem clock_choice (ι : Type) [Fintype ι] [DecidableEq ι] (h : 2 ≤ Fintype.card ι) :
    ∃ p : Law Trice, 3*(block (fun _ : ι => p)).mass (fun x => ∑ i, x i = 0) ≤ clockFactor := by
  obtain ⟨p,hp⟩ := clock_length h
  exact ⟨p,by rw [clock_formula]; exact hp⟩

end FormalResearch.Discrete.Tight
