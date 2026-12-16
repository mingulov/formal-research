import FormalResearch.Discrete.FanMesaBalance

/-!
# A single scale for a matching price test
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t s x y z g H B T N R Z F : ℝ}

theorem mesa_choose (p : 0 < u) (_q : u ≤ 1) (b : 0 < B)
    (l : L=B*d) (w : 1 ≤ d) (n : 1 ≤ H) (r : s=u/4) :
    ∃ z g : ℝ, 0 < g ∧ g < u ∧ z=g*L ∧ s*B ≤ z ∧
      z=s*min L (B*H) ∧ log ((1+g/u)^d) ≤ H/4 := by
  have i : (1:ℝ) ≤ d := by exact_mod_cast w
  have m := zero_lt_one.trans_le i
  have k := zero_lt_one.trans_le n
  have lp : 0 < L := by rw [l];positivity
  have sp : 0 < s := by rw [r];positivity
  let z := s*min L (B*H)
  let g := z/L
  have zp : 0 < z := by unfold z;positivity
  have j : z=g*L := (div_mul_cancel₀ z lp.ne').symm
  have x : g ≤ s := (div_le_iff₀ lp).mpr
    (mul_le_mul_of_nonneg_left (min_le_left _ _) sp.le)
  have t : 0 < g := div_pos zp lp
  refine ⟨z,g,t,by linarith only [r,x,p],j,?_,rfl,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (le_min (by rw [l];exact le_mul_of_one_le_right b.le i)
        (le_mul_of_one_le_right b.le n)) sp.le
  have h : z ≤ s*(B*H) := mul_le_mul_of_nonneg_left (min_le_right _ _) sp.le
  have o : (d:ℝ)*(g/u) ≤ H/4 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    apply le_of_mul_le_mul_left _ b
    rw [r] at h
    rw [l] at j
    linarith only [h,j]
  rw [log_pow]
  have y := log_le_sub_one_of_pos (by positivity : 0 < 1+g/u)
  linarith only [o,mul_le_mul_of_nonneg_left y m.le]

theorem mesa_numerator (p : 0 < u) (_n : 0 < s) (i : s ≤ 1)
    (r : 0 < x) (q : 0 < y) (t : s*x^d ≤ y^d) :
    s*mesaBase m u x^d ≤ mesaBase m u y^d := by
  have xp : 0 < mesaBase m u x := by unfold mesaBase;positivity
  rcases le_total x y with h|h
  · refine (mul_le_of_le_one_left (pow_pos xp _).le i).trans (pow_le_pow_left₀ xp.le ?_ _)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))) p.le
  have k : mesaBase m u x*y ≤ mesaBase m u y*x := by
    unfold mesaBase
    linarith only [mul_le_mul_of_nonneg_left h p.le]
  have z := pow_le_pow_left₀ (mul_pos xp q).le k d
  rw [mul_pow,mul_pow] at z
  apply le_of_mul_le_mul_right _ (pow_pos r d)
  linarith only [z,mul_le_mul_of_nonneg_left t (pow_pos xp d).le]

end FormalResearch.Discrete.Paths.Fan
