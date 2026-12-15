import FormalResearch.Discrete.FanDuoSharp

/-!
# Exact integer dilation on a free binary star

Multiplying the number of leaves by r transforms a unit optimum
into at most the ordinary one-star loss for r leaves, with equality
attained on a genuine binary equality table.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {r : ℕ}

theorem duo_mul_arg (hd : 2 ≤ d) (hr : 2 ≤ r) :
    freeArg d (d*r) ^ d = corner r := by
  have g : d < d*r := lt_mul_of_one_lt_right (by omega) (by omega)
  obtain ⟨p,_,a⟩ := free_arg hd g
  obtain ⟨t,_,b⟩ := corner_spec hr
  rw [Nat.cast_mul,show d*r-d=d*(r-1) by rw [Nat.mul_sub,mul_one],pow_mul,mul_assoc] at a
  apply (pow_left_inj₀ (pow_pos p d).le t.le (by omega : r-1 ≠ 0)).mp
  apply mul_left_cancel₀ (by positivity : (r:ℝ) ≠ 0)
  rw [b]
  exact mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0) (by rw [a,mul_one])

theorem duo_mul_retention (hd : 2 ≤ d) (hr : 2 ≤ r) :
    freeRetention d (d*r) = retained r := by
  rw [freeRetention,pow_mul,duo_mul_arg hd hr,retained]

theorem duo_mul_iff (hd : 2 ≤ d) (hr : 2 ≤ r) (C : ℝ) :
    DuoUnit d (d*r) C ↔ loss r ≤ C := by
  rw [duo_unit_iff hd (lt_mul_of_one_lt_right (by omega) (by omega)),
    duo_mul_retention hd hr,loss]

theorem duo_double_iff (hd : 2 ≤ d) (C : ℝ) :
    DuoUnit d (d+d) C ↔ 4/3 ≤ C := by
  rw [← mul_two,duo_mul_iff hd le_rfl,loss_two]

end FormalResearch.Discrete.Paths.Fan
