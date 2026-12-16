import FormalResearch.Discrete.FanBudgetSplit

/-!
# A two-type quota plan

Allocate the high type at its full earlier-pin budget A=a/P.
Its one-slot bonus is chosen as large as the high support permits.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


theorem power_chord (qn : 0 ≤ q) (ql : q ≤ 1) (m k : ℕ) :
    ((m:ℝ)+k)*q^m ≤ k+m*q^(m+k) := by
  have t := one_add_mul_le_pow (show -2 ≤ 1-q by linarith) m
  have g : (1+m*(1-q))*q^m ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right t (pow_nonneg qn _)) ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) qn) (by nlinarith [sq_nonneg (1-q)])
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_left (at_least_one_trial k qn ql).2
      (mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (pow_nonneg qn m))]

theorem intermediate_split (hd : 2 ≤ d) (hk : k ≤ d) (qn : 0 ≤ q) (ql : q ≤ 1)
    (yn : 0 ≤ y) (a : A*(1-u)+y ≤ 1) (b : A+y*q^d ≤ 1) :
    A*(1-k*(u/d)) + y*q^(d-k) ≤ 1 := by
  have e := power_chord qn ql (d-k) k
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,sub_add_cancel] at e
  have dp : (0:ℝ) < d := by positivity
  apply le_of_mul_le_mul_right _ dp
  have z : (u/d)*d = u := div_mul_cancel₀ _ dp.ne'
  linarith only [mul_le_mul_of_nonneg_left e yn,
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (Nat.cast_le.mpr hk : (k:ℝ) ≤ d)),
    congrArg (fun x : ℝ => A*k*x) z]

def RowBudget (d : ℕ) (P W a b : ℝ) :=
  W ≤ 1 ∧ W ≤ a/P + (b/P)^d ∧ W ≤ a/P + (1-a)/P * (b/P)^d

theorem row_budget_of_star (hp : 0 < P) (pl : P < 1)
    (budget : StarBudget d P W) (an : 0 ≤ a) (n : 0 ≤ b) (bl : b < P)
    (cl : c ≤ 1) (e : a*c+(1-a)*b = P) : RowBudget d P W a b := by
  exact ⟨budget.1,test_extend budget hp pl (div_nonneg n hp.le) ((div_le_one hp).mpr bl.le)
    an cl (by rw [mul_div_cancel₀ _ hp.ne']; exact e)⟩

theorem star_plan_for (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (budget : RowBudget d P W a b) (an : 0 ≤ a) (al : a < P)
    (bl : b < P) (cp : P < c) (cl : c ≤ 1)
    (e : a*c+(1-a)*b = P) :
    0 < b ∧ ∃ u y : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u*b ≤ d*(c-P) ∧
      0 ≤ y ∧ P*y ≤ 1-a ∧ W ≤ a/P+y*(b/P)^d ∧
      ∀ k : ℕ, k ≤ d → a/P*(1-k*(u/d)) + y*(b/P)^(d-k) ≤ 1 := by
  have bp : 0 < b := by
    by_contra! h
    linarith only [e,mul_le_of_le_one_right an cl,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-a by linarith) h,al]
  let q := b/P
  have n : 0 < q := div_pos bp hp
  have l : q ≤ 1 := (div_le_one hp).mpr bl.le
  let u := min 1 (d*(c-P)/b)
  have f : 0 ≤ u := le_min zero_le_one (div_nonneg
    (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr cp.le)) bp.le)
  have z : 0 ≤ 1-a := by linarith
  have j := budget.2
  have k : u = 1 ∨ (a/P)*u*q = d*((1-a)/P)*(1-q) := by
    rcases le_total 1 (d*(c-P)/b) with w|w
    · exact Or.inl (min_eq_left w)
    right
    unfold u q
    rw [min_eq_right w]
    field_simp
    linarith only [e]
  obtain ⟨y,r,t,v,w,g⟩ := split_plan hd (div_nonneg an hp.le) ((div_le_one hp).mpr al.le)
    (div_nonneg z hp.le) n l f budget.1 j k
  exact ⟨bp,u,y,f,min_le_left _ _,(le_div_iff₀ bp).mp (min_le_right _ _),r,
    by rw [mul_comm]; exact (le_div_iff₀ hp).mp t,w,
    fun k hk => intermediate_split hd hk n.le l r v g⟩

theorem star_plan (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (budget : StarBudget d P W) (an : 0 ≤ a) (al : a < P)
    (bl : b < P) (cp : P < c) (cl : c ≤ 1)
    (e : a*c+(1-a)*b = P) :
    0 < b ∧ ∃ u y : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u*b ≤ d*(c-P) ∧
      0 ≤ y ∧ P*y ≤ 1-a ∧ W ≤ a/P+y*(b/P)^d ∧
      ∀ k : ℕ, k ≤ d → a/P*(1-k*(u/d)) + y*(b/P)^(d-k) ≤ 1 := by
  have n : 0 ≤ b := by
    by_contra! h
    linarith only [e,mul_le_of_le_one_right an cl,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-a by linarith) h.le,al]
  exact star_plan_for hd hp pl (row_budget_of_star hp pl budget an n bl cl e) an al bl cp cl e

end FormalResearch.Discrete.Paths.Fan
