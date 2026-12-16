import FormalResearch.Discrete.FanCutoffWindow

/-!
# Freezing the degree floor throughout the critical alphabet range
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

theorem cut_critical_test (v : 1 ≤ a) (u : 1 ≤ c) (f : 2*a*(c+1) ≤ 2^a) :
    ∃ Q : ℝ, 0 ≤ Q ∧ Q < 1 ∧ Q^(a+1) ≤ 2*Q-1 ∧ c*(2*Q)^a ≤ c+1 := by
  have d : (1:ℝ) ≤ a := by exact_mod_cast v
  have y : (1:ℝ) ≤ c := by exact_mod_cast u
  have p : (0:ℝ) < a := by linarith only [d]
  have z : (0:ℝ) < c := by linarith only [y]
  let x := 1/((a:ℝ)*(c+1))
  have xp : 0 < x := by unfold x;positivity
  have xl : x ≤ 1/2 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul d (add_le_add_left y 1) (by norm_num) p.le]
  let Q := (1+x)/2
  have t : 0 ≤ Q := by unfold Q;positivity
  have l : Q < 1 := by unfold Q;linarith only [xl]
  have m : (1-(a:ℝ)*x)*(c+1) = c := by unfold x;field_simp;ring
  have b := mul_le_mul_of_nonneg_right (cut_bernoulli a x xp.le)
    (show 0 ≤ (c:ℝ)+1 by positivity)
  rw [mul_assoc,m,one_mul,mul_comm,show 1+x=2*Q by unfold Q;ring] at b
  refine ⟨Q,t,l,?_,b⟩
  have j : (2*Q)^a ≤ 2 :=
    le_of_mul_le_mul_left (by linarith only [b,y]) z
  rw [mul_pow] at j
  have w : (2:ℝ)*a*(c+1) ≤ 2^a := by exact_mod_cast f
  have i : (2:ℝ) ≤ 2^a*x := by
    unfold x
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [w]
  rw [show 2*Q-1=x by unfold Q;ring]
  exact (pow_le_pow_of_le_one t l.le (Nat.le_succ a)).trans
    (le_of_mul_le_mul_left (j.trans i) (by positivity : (0:ℝ)<2^a))

theorem cut_critical_lower (nn : 1 ≤ n) (ne : 1 ≤ e) (v : 1 ≤ a)
    (size : n=c*2^a) (q : P = (e:ℝ)/(n:ℝ)^2) (p : 1/2 < P) :
    c ≤ cutFloor n e a := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n from nn)
  have i : (n:ℝ)=c*2^a := by exact_mod_cast size
  have z : (n:ℝ)*(1/2:ℝ)^a = c := by rw [i,mul_assoc,← mul_pow];norm_num
  exact (cut_floor nn ne v q).mpr
    (z.symm.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ p (by norm_num) (by omega : a ≠ 0)) np))

theorem cut_critical_floor (nn : 1 ≤ n) (ne : 1 ≤ e) (v : 1 ≤ a) (u : 1 ≤ c)
    (f : 2*a*(c+1) ≤ 2^a) (size : n=c*2^a)
    (q : P = (e:ℝ)/(n:ℝ)^2) (p : 1/2 < P)
    (l : P < 1) (w : 2*P-1 < P^(a+1)) :
    cutFloor n e a = c := by
  have hp : 0 < P := by linarith only [p]
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n from nn)
  have i : (n:ℝ)=c*2^a := by exact_mod_cast size
  have b := cut_critical_lower nn ne v size q p
  obtain ⟨Q,t,r,x,g⟩ := cut_critical_test v u f
  have y := (cut_floor nn ne v q).mp (le_refl (cutFloor n e a))
  have j := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (cut_compare l w t r x).le a) np.le
  have o := y.trans_le j
  rw [i,mul_assoc,← mul_pow] at o
  have d : cutFloor n e a < c+1 := by exact_mod_cast o.trans_le g
  omega

end FormalResearch.Discrete.Paths.Fan
