import FormalResearch.Discrete.FanSwap

/-!
# Deleting edges of a reverse star

One deleted edge of an unrestricted reverse star costs at most
the inverse of the one-edge density, regardless of its degree.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def moment (p : Law V) (q : V → ℝ) (k : ℕ) := p.av (fun x => q x ^ k)

theorem moment_step (p : Law V) {q : V → ℝ} (h : ∀ x, 0 ≤ q x) (k : ℕ) :
    p.av q * moment p q k ≤ moment p q (k+1) := by
  let a := p.av q
  have n : 0 ≤ a := av_nn p h
  have z : p.av (fun x => a^k * (q x - a)) ≤
      p.av (fun x => q x^(k+1) - a*q x^k) := by
    apply p.av_le
    intro x
    rw [pow_succ]
    rcases le_total a (q x) with l | l
    · nlinarith only [mul_nonneg (sub_nonneg.mpr l)
        (sub_nonneg.mpr (pow_le_pow_left₀ n l k))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr l)
        (sub_nonneg.mpr (pow_le_pow_left₀ (h x) l k))]
  rw [p.av_scale,p.av_sub,p.av_const,show p.av q = a from rfl,sub_self,mul_zero,
    p.av_sub,p.av_scale,sub_nonneg] at z
  exact z

theorem moment_gap (p : Law V) {q : V → ℝ} (h : ∀ x, 0 ≤ q x) (k n : ℕ) :
    (p.av q)^n * moment p q k ≤ moment p q (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (av_nn p h)).trans (moment_step _ h _)

end FormalResearch.Discrete.Paths.Fan
