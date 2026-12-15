import FormalResearch.Discrete.FanRejection

/-!
# A common chord for both cover bounds

The same interpolation coefficients work for any number of leaves.
The high endpoint has law concentrated on a certain success.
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


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


theorem rejection_chord (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (an : 0 ≤ a) (al : a ≤ 1) (bn : 0 ≤ b) (bl : b < P)
    (cp : P < c) (cl : c ≤ 1) (e : a*c+(1-a)*b = P) :
    let M := a*rejectScore d P c + (1-a)*rejectScore d P b
    M ≤ 1 ∧ M ≤ a/P + (b/P)^d ∧ M ≤ a/P + (1-a)/P * (b/P)^d := by
  intro M
  let r := a*((1-c)/(1-P))
  let v := (1-a)*((1-b)/(1-P))
  let x := universalShare P (b/P)
  let Y := orValue d P (b/P)
  have f := sub_pos.mpr pl
  have g := sub_pos.mpr (bl.trans pl)
  have rn : 0 ≤ r := mul_nonneg an (div_nonneg (sub_nonneg.mpr cl) f.le)
  have vn : 0 ≤ v := mul_nonneg (sub_nonneg.mpr al) (div_nonneg g.le f.le)
  have z : r + v = 1 := by unfold r v; field_simp; linarith
  have j : v*(1-x) = 1-a := by
    unfold v x universalShare
    rw [mul_div_cancel₀ _ hp.ne']
    field_simp
    ring
  have k : r + v*x = a := by linarith only [z,j]
  have m : M = r+v*Y := by
    unfold M
    rw [rejectScore_above _ hp pl cp.le,rejectScore,min_eq_right ((div_le_one hp).mpr bl.le),
      ← mul_assoc (1-a)]
  have cap : Y ≤ x/P + min ((b/P)^d) ((1-x)/P*(b/P)^d) := by
    unfold Y orValue
    rw [if_pos hd]
    exact min_le_right _ _
  have s : r + v*(x/P) ≤ a/P := by
    rw [← mul_div_assoc,← k,add_div]
    exact add_le_add_left ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right rn pl.le)) _
  rw [m]
  refine ⟨le_trans (add_le_add_right
    (mul_le_of_le_one_right vn (orValue_le _ _ _)) _) z.le,?_,?_⟩
  · have l := mul_le_mul_of_nonneg_left (cap.trans (add_le_add_right (min_le_left _ _) _)) vn
    linarith only [l,s,mul_le_of_le_one_left (pow_nonneg (div_nonneg bn hp.le) d)
      (by linarith : v ≤ 1)]
  have l := mul_le_mul_of_nonneg_left (cap.trans (add_le_add_right (min_le_right _ _) _)) vn
  rw [mul_add,← mul_assoc,← mul_div_assoc v (1-x),j] at l
  linarith only [l,s]
end FormalResearch.Discrete.Paths.Fan
