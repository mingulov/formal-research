import FormalResearch.Discrete.FanSaddleUnique

/-!
# The sum of two deficits cannot exhaust both neighborhoods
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
theorem saddle_debt (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) :
    (∀ z, 0 ≤ ridgeDebt R v q y z) ∧
    ∑ z, ridgeDebt R v q y z = q.p y*(brushCol R v y-1/2) := by
  constructor
  · intro z
    unfold ridgeDebt
    split_ifs with n
    · exact le_rfl
    exact mul_nonneg (q.nn z) (sub_pos.mpr (saddle_unique r e n)).le
  have g (z) : ridgeDebt R v q y z =
      q.p z*(1/2-brushCol R v z) + (if z=y then q.p y*(brushCol R v y-1/2) else 0) := by
    by_cases n : z=y
    · subst z
      simp [ridgeDebt]
      ring
    simp [ridgeDebt,n]
  simp_rw [g]
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
  change q.av (fun z => 1/2-brushCol R v z) + _ = _
  rw [Law.av_sub,Law.av_const,r.col,sub_self,zero_add]


theorem saddle_dual (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) (f : w ≠ y) (o : z ≠ w) :
    q.p z*(1/2-brushCol R v z) + q.p w*(1/2-brushCol R v w) ≤
      q.p y*(brushCol R v y-1/2) := by
  obtain ⟨n,b⟩ := saddle_debt r e
  have t := (sum_le_sum_of_subset_of_nonneg (subset_univ ({z,w}:Finset V))
    (fun i _ _ => n i)).trans_eq b
  rw [sum_pair o,ridgeDebt,ridgeDebt,if_neg d,if_neg f] at t
  exact t

theorem saddle_three (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) (f : w ≠ y) (o : z ≠ w) :
    11/8 ≤ brushCol R v y + brushCol R v z + brushCol R v w := by
  have t := saddle_dual r e d f o
  have j := (saddle_more r e d).2.2.2
  have k := (saddle_more r e f).2.2.2
  have g := saddle_high r e
  have p := (mul_pos r.cost r.gap).trans_le g.1.1
  apply le_of_mul_le_mul_left _ p
  linarith only [t,mul_le_mul_of_nonneg_right j (sub_nonneg.mpr (saddle_unique r e d).le),
    mul_le_mul_of_nonneg_right k (sub_nonneg.mpr (saddle_unique r e f).le),
    mul_le_mul_of_nonneg_left g.2.2 p.le]

end FormalResearch.Discrete.Paths.Fan
