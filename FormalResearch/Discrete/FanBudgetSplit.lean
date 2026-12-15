import FormalResearch.Discrete.FanOrTest

/-!
# Paying all intermediate later-only pins

A fraction u of the high-row tuples are forced to use one
high-only slot. For later-only pins inside the low support, only
the two endpoint counts need to be checked.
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


theorem late_split (hd : 2 ≤ d) (hu : 0 ≤ u) (an : 0 ≤ A)
    (al : A ≤ 1) (bn : 0 ≤ B) (qn : 0 < q) (ql : q ≤ 1)
    (e : A*u*q = d*B*(1-q)) (small : 1-A+A*u ≤ B) :
    1 ≤ A+(1-A+A*u)*q^d := by
  have v := (at_least_one_trial (d-1) qn.le ql).2
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at v
  have z : 1-A ≤ B*q^(d-1) := by
    have t : (d:ℝ)*(1-q)*B ≤ A*u := by
      linarith only [e,mul_le_of_le_one_right (mul_nonneg an hu) ql]
    linarith only [small,t,mul_le_mul_of_nonneg_right v bn,mul_nonneg bn (sub_nonneg.mpr ql)]
  have g : A*u*q^d = d*B*(1-q)*q^(d-1) := by
    rw [← e,mul_assoc (A*u),← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
  linarith only [g,mul_le_mul_of_nonneg_left (at_least_one_trial d qn.le ql).2
    (sub_nonneg.mpr al),mul_le_mul_of_nonneg_left z
      (mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (sub_nonneg.mpr ql))]

theorem split_plan (hd : 2 ≤ d) (an : 0 ≤ A) (al : A ≤ 1)
    (bn : 0 ≤ B) (qn : 0 < q) (ql : q ≤ 1)
    (hu : 0 ≤ u) (w : W ≤ 1)
    (test : W ≤ A+q^d ∧ W ≤ A+B*q^d)
    (g : u = 1 ∨ A*u*q = d*B*(1-q)) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ B ∧ A*(1-u)+y ≤ 1 ∧ W ≤ A+y*q^d ∧ A+y*q^d ≤ 1 := by
  let T := 1-A+A*u
  have tp : 0 ≤ T := add_nonneg (sub_nonneg.mpr al) (mul_nonneg an hu)
  have f : W ≤ A+T*q^d := by
    rcases le_total T B with e|e
    · rcases g with r|r
      · simpa only [T,r,mul_one,sub_add_cancel,one_mul] using test.1
      exact w.trans (late_split hd hu an al bn qn ql r e)
    exact test.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right e (by positivity)) _)
  let y := max 0 ((W-A)/q^d)
  have r : 0 < q^d := by positivity
  have yb : y ≤ B := max_le bn ((div_le_iff₀ r).mpr (by linarith only [test.2]))
  have yt : y ≤ T := max_le tp ((div_le_iff₀ r).mpr (by linarith only [f]))
  have yl : W-A ≤ y*q^d := (div_le_iff₀ r).mp (le_max_right _ _)
  have yu : y ≤ (1-A)/q^d :=
    max_le (div_nonneg (sub_nonneg.mpr al) r.le) (div_le_div_of_nonneg_right
      (sub_le_sub_right w A) r.le)
  unfold T at yt
  exact ⟨y,le_max_left _ _,yb,by linarith only [yt],by linarith only [yl],
    by linarith only [(le_div_iff₀ r).mp yu]⟩

end FormalResearch.Discrete.Paths.Fan
