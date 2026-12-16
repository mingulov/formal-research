import FormalResearch.Discrete.FanSpreadMass

/-!
# A single good column with three simultaneous mass guarantees
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ}

theorem spread_threshold (hp : 0 < P) (pl : P ≤ 1) (nb : 1 ≤ b)
    (g : overlapCut (1/8) P b h) :
    7/8*P ≤ h ∧ P-1/b ≤ h ∧ P ≤ (1+1/b)*h := by
  have m : (1:ℝ) ≤ b := by exact_mod_cast nb
  have k : (0:ℝ) < b := by positivity
  have w : P-h ≤ (1/8)*P/b := by
    unfold overlapCut at g
    rw [mul_comm (1/8:ℝ),mul_div_assoc]
    linarith only [g]
  have u : 7/8*P ≤ h := by
    linarith only [w,div_le_self (by positivity : 0 ≤ 1/8*P) m]
  refine ⟨u,?_,?_⟩
  · linarith only [w,div_le_div_of_nonneg_right
      (by linarith only [pl] : 1/8*P ≤ 1) k.le]
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [w,div_le_div_of_nonneg_right (by linarith only [u,hp] : 1/8*P ≤ h) k.le]

theorem spread_hub (hp : 0 < P) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (nb : 1 ≤ b) :
    ∃ v, 7/8*P ≤ brushCol R (p 1) v ∧ P-1/b ≤ brushCol R (p 1) v ∧
      P ≤ (1+1/b)*brushCol R (p 1) v ∧
      P^b ≤ (1+8*(M:ℝ))*(p 0).p v ∧ P ≤ 9*b*M*(p 0).p v ∧
      P ≤ (1+8*b*(1-P))*M*(p 0).p v := by
  let H := fun y => overlapCut (1/8) P b (brushCol R (p 1) y)
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  have h : 1/8*P^b ≤ (p 0).mass H := overlap_rich nb (by norm_num) (by norm_num) hp e
  obtain ⟨v,t,u⟩ := spread_max size ((by positivity : 0 < 1/8*P^b).trans_le h)
  obtain ⟨w,x,y⟩ := spread_threshold hp pl nb t
  have g := spread_average ((brush_means p R).2.trans e) (fun v => (brush_col _ v).2)
    (P*(1-1/8/(b:ℝ)))
  change _ ≤ _*(p 0).mass H at g
  have a := mul_le_mul_of_nonneg_left g (show 0 ≤ 8*(b:ℝ) by positivity)
  have k : P ≤ (P+8*b*(1-P))*(p 0).mass H := by
    have j : (0:ℝ) < b := by positivity
    field_simp at a
    linarith only [a]
  have l : P ≤ (1+8*b*(1-P))*M*(p 0).p v := by
    rw [mul_assoc (1+8*b*(1-P))]
    refine k.trans (mul_le_mul ?_ u (Law.mass_nonneg _ _) ?_)
    · linarith only [pl]
    · have := sub_nonneg.mpr pl; positivity
  have f := (p 0).nn v
  refine ⟨v,w,x,y,by linarith only [h,u,f],?_,l⟩
  exact l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [show (1:ℝ) ≤ b by exact_mod_cast nb,mul_nonneg (Nat.cast_nonneg b) hp.le])
    (Nat.cast_nonneg _)) f)

end FormalResearch.Discrete.Paths.Fan
