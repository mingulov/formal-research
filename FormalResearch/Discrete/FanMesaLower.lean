import FormalResearch.Discrete.FanMesaCost

/-!
# The explicit price choice achieves the cap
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

theorem mesa_cap_scale (_l : 1 ≤ L) (u' : 0 < s) (z' : z=s*min L (B*H)) :
    s^a * mesaCap a d L B T H ≤ z^a := by
  rw [z',mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_pos u' a).le
  rcases le_total L (B*H) with n|n
  · rw [min_eq_left n]
    exact min_le_left _ _
  rw [min_eq_right n]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem mesa_lower_cap (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d)
    (m' : m+1=2^a) (u' : u=(1/2)^a) (s' : s=u/4)
    (f : saddleFit m a b d C) :
    mesaCap a d (mesaL b) (mesaB b d) (mesaT a b d) (mesaH a b d) ≤
      mesaConstant a s*C := by
  have em : m=2^a-1 := by omega
  subst m
  obtain ⟨l,p,e,x,t,_,n,_⟩ := mesa_data a (show 1 ≤ b by omega) k
  have up : 0 < u := by rw [u'];positivity
  have uq : u ≤ 1 := by rw [u'];exact pow_le_one₀ (by norm_num) (by norm_num)
  have un := mesa_unit u' m'
  have sp : 0 < s := by rw [s'];positivity
  have sq : s ≤ 1 := by linarith only [s',uq]
  obtain ⟨z,g,gp,gq,j,i,h,r⟩ := mesa_choose up uq p e k n s'
  have b0 := mesa_cap_scale (a:=a) (d:=d) (T:=mesaT a b d) l sp h
  have zp : 0 < z := by rw [j];exact mul_pos gp (zero_lt_one.trans_le l)
  rcases le_or_gt z 1 with q|q
  · exact mesa_scale a sp f.1 (b0.trans ((pow_le_one₀ zp.le q).trans f.1))
  obtain ⟨y,hy,y'⟩ := saddle_root q.le k
  have yp := zero_lt_one.trans_le hy
  have yy : 1 < y := by
    by_contra! o
    exact q.not_ge (y' ▸ pow_le_one₀ yp.le o)
  have i' : s*mesaX b d^d ≤ y^d := by rw [t,y'];exact i
  have j' := mesa_test f u' un gp gq yy j y'
  have pr : mesaT a b d=mesaBase (2^a-1) u (mesaX b d) ^ d := by rw [u'];rfl
  have j0 : s*mesaT a b d ≤ mesaBase (2^a-1) u y ^ d := by
    rw [pr]
    exact mesa_numerator up sp sq x yp i'
  apply mesa_low v f.1 up uq sp sq gp rfl j' b0 j0
  all_goals
    have ht := mesa_gain v up un x t pr (H:=mesaH a b d) rfl (by positivity) r
      (Z:=mesaCap a d (mesaL b) (mesaB b d) (mesaT a b d) (mesaH a b d))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    first | exact ht.1 | exact ht.2

end FormalResearch.Discrete.Paths.Fan
