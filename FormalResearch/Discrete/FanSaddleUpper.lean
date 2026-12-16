import FormalResearch.Discrete.FanSaddleCeiling

/-!
# The whole price envelope suffices by product sampling
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

def saddleB (a m : ℕ) :=
  max (cuspConstant a m)
    (max (ridgeConstant a ((1/2)^a/4)) (saddleWallBill a m (saddleE a)))

def saddleConstant (a m : ℕ) :=
  max (slateConstant a (m+2)) (saddleB a m * saddleA a m)

theorem saddle_deep (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m' : m+1=2^U.card) (f : saddleFit m U.card W.card J.card C)
    (j : D=saddleA U.card m*C)
    (l : gaugeIndex W.card ≤ D) :
    SpreadAt A (m+2) (1/2) (saddleB U.card m*D) := by
  let u : ℝ := (1/2)^U.card
  let L := gaugeIndex W.card
  let ε := saddleE U.card
  have up : 0 < u := by unfold u;positivity
  have w : (1:ℝ) ≤ W.card := by
    exact_mod_cast (show 1 ≤ W.card from card_pos.mpr ⟨_,(cluster_shared r).2⟩)
  have lp := (gauge_index w).1
  have dp := (zero_le_one.trans lp).trans l
  intro V _ size p R e
  rcases le_total (L^U.card) D with t|t
  · exact spread_enlarge (saddle_ceiling r a m' t size p R e)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dp)
  obtain ⟨P,Q,b,k,h,d,v,x⟩ := saddle_tilt up lp l (card_pos.mpr r.nonempty)
  rcases le_total P (u/4) with n|n
  · exact spread_enlarge (saddle_cheap r a m' rfl l b n d size p R e)
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dp)
  have g := saddle_separate a (ε:=ε) rfl f j rfl m' rfl lp n k x t
  obtain ⟨o,q,_,_⟩ := saddle_small a (ε:=ε) rfl (u:=u) rfl
  have y := saddle_force a (ε:=ε) rfl f j rfl rfl lp b
    (by linarith only [g,o] : P < Q) h t d.ge v.ge
  have c := (saddle_trial a (ε:=ε) rfl f j).1.trans_eq d.symm
  exact spread_enlarge (saddle_boot r a m' f o (q.trans n) g h y.le c d.le v.le size p R e)
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dp)

/-- An envelope test on two scalar prices suffices simultaneously
for the entire alphabet, with independent coordinate laws. -/
theorem saddle_upper (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m' : m+1=2^U.card) (f : saddleFit m U.card W.card J.card C) :
    SpreadAt A (m+2) (1/2) (saddleConstant U.card m*C) := by
  have w : 1 ≤ W.card := card_pos.mpr ⟨_,(cluster_shared r).2⟩
  have n := zero_le_one.trans f.1
  intro V _ size p R e
  by_cases b : slateSparse U.card W.card J.card
  · have j : 2^U.card+1=m+2 := by omega
    have s := slate_joint r a b (V:=V)
    rw [j] at s
    refine spread_enlarge (s size p R e) (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) n))
    apply mul_le_mul_of_nonneg_left f.2.1
    unfold slateConstant slateBill slateT rimK
    positivity
  have l := (saddle_dense m' w (card_pos.mpr r.nonempty) f.2.1 b).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (2*(16/saddleE U.card)^U.card)) n)
  refine spread_enlarge (saddle_deep r a m' f rfl l size p R e) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) n

end FormalResearch.Discrete.Paths.Fan
