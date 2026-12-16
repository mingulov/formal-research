import FormalResearch.Discrete.FanConeTable

/-!
# Two row masses, arbitrary overlaps

The earlier letter need not itself be binary. Every balancing
pair of rows uses the same normalized split and the same tariff.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b c x y : ℝ}
variable {I E : Type} [Fintype I] [DecidableEq I]
variable {J : Finset I} {L : Pattern 2 I E} {i : I}
variable {β : Law V} {G : V → V → Prop}

theorem slice_prepaid (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (budget : RowBudget J.card P W a b) (bl : b < P) (ch : P < c)
    (mean : a*c+(1-a)*b = P) (w : Law V)
    (e : w.av (fun v => β.mass (G v)) = P)
    (two : ∀ v, β.mass (G v) = b ∨ β.mass (G v) = c) :
    Prepaid β G J P W w.p := by
  apply paidBy_all (φ:=fun _ => W) _ _ w e
  · intro j l hj hl x y xp yp v
    have r := (two j).resolve_left (fun f => (f.trans_lt bl).not_ge hj.le)
    have s := (two l).resolve_right (fun f => (ch.trans_eq f.symm).not_ge hl.le)
    have t := add_pos xp yp
    have f : (x+y)*a = x := by
      rw [r,s] at v
      apply mul_right_cancel₀ (sub_pos.mpr (bl.trans ch)).ne'
      linarith only [v,congrArg (fun z : ℝ => (x+y)*z) mean]
    have g : (x+y)*(1-a) = y := by linarith
    have an := nonneg_of_mul_nonneg_right (xp.le.trans_eq f.symm) t
    have al := sub_nonneg.mp (nonneg_of_mul_nonneg_right (yp.le.trans_eq g.symm) t)
    have h := prepaid_offer (G:=G) j l (offer_pair_for hd hp pl (by rwa [s] : RowBudget
      J.card P W a (β.mass (G l))) an al hl hj (by rwa [r,s]))
    have z : (x+y) • (rowFee j a + rowFee l (1-a)) = rowFee j x + rowFee l y := by
      rw [smul_add,rowFee_smul,rowFee_smul,f,g]
    rw [← z]
    exact prepaid_smul t.le h
  · exact fun v t {_} n => prepaid_flat hp pl budget.1 v t n

theorem slice_floor (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (pos : 0 < W) (budget : RowBudget d P W a b)
    (bl : b < P) (ch : P < c) (mean : a*c+(1-a)*b = P)
    (two : ∀ v, rowMass p R v = b ∨ rowMass p R v = c) :
    W ≤ starMass d p R := by
  apply inverse_feasible pos
  apply star_prepaid (Fan.one_copy (show 0 < d by omega)) hp pl pos e
  exact slice_prepaid (by rw [copies_active]; exact hd) hp pl (by rw [copies_active]; exact budget)
    bl ch mean (p 1) ((row_mean p R).trans e) two

end FormalResearch.Discrete.Paths.Fan
