import FormalResearch.Discrete.FanStepDifference

/-!
# A floor retaining all low moments at a common discount

Allocate the high rows their full mixed cost if a<p and pay
a share (p−a)/(1−a) of every low row. This is a conservative
use of the premium sampler: none of its redraw credit is needed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}

theorem low_sum_bounds (hp : 0 < P) (e : Paths.density p R = P) (d : ℕ) :
    0 ≤ lowSum p R P d ∧ lowSum p R P d ≤ 1-surviving p R P := by
  let l := lowWeight (p 1) (rowMass p R) P
  have t := (weight_means (b₀:=rowMass p R) hp ((row_mean p R).trans e)).1
  change (∑ i, l i) = 1-surviving p R P at t
  rw [← t]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg
      ((weight_split (p 1) (rowMass p R) P i).2.1.elim Eq.ge (fun x => x.1.le))
      (pow_nonneg (div_nonneg (Law.mass_nonneg _ _) hp.le) d)
  apply sum_le_sum
  intro i _
  unfold l lowWeight
  split
  next v =>
    exact mul_le_of_le_one_right (Law.nn _ _) (pow_le_one₀
      (div_nonneg (Law.mass_nonneg _ _) hp.le) ((div_le_one hp).mpr v.le))
  simp

theorem moment_floor (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (ha : surviving p R P = a) (ap : a < P) :
    a + ((P-a)/(1-a))*lowSum p R P d ≤ P*starMass d p R := by
  let b₀ := rowMass p R
  let u := (P-a)/(1-a)
  let W := (a + u*lowSum p R P d)/P
  have f := sub_pos.mpr (ap.trans pl)
  have w : 0 ≤ u := div_nonneg (sub_nonneg.mpr ap.le) f.le
  have t : u*(1-a) = P-a := div_mul_cancel₀ _ f.ne'
  obtain ⟨l,m⟩ := low_sum_bounds hp e d
  rw [ha] at m
  have j := mul_le_mul_of_nonneg_left m w
  have s : 0 < a := ha ▸ surviving_pos e
  have n : 0 < W := div_pos (add_pos_of_pos_of_nonneg s (mul_nonneg w l)) hp
  have r : P*W = a + u*lowSum p R P d := mul_div_cancel₀ _ hp.ne'
  rw [← r]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply inverse_feasible n
  apply star_prepaid (Fan.one_copy (by omega : 0 < d)) hp pl n e
  apply premium_prepaid_with (by rw [copies_active]; exact hd) hp pl
  have ab : highMass (p 1) b₀ P = a := ha
  change ∃ v : ℝ, ∃ θ : Law V, (∀ i, 0 < θ.p i → b₀ i < P) ∧
    (∀ i, lowWeight (p 1) b₀ P i * (1-(b₀ i/P)^_) = θ.p i * ((1-highMass (p 1) b₀ P)-_)) ∧ _
  rw [copies_active]
  obtain ⟨_,θ,y,z,_⟩ := premium_plan hd hp pl (b₀:=b₀) (fun _ => Law.mass_nonneg _ _)
    (fun _ => Law.mass_one _ _) ((row_mean p R).trans e) (ab.trans_lt ap)
  have v := (rate_totals hp pl d (b₀:=b₀) (fun _ => Law.mass_one _ _)
    (fun i => (weight_split (p 1) b₀ P i).1)).1
  refine ⟨u,θ,y,z,w,(div_le_one f).mpr (by linarith),?_,?_,?_⟩
  · change u*(1-highMass (p 1) b₀ P) ≤ P-highMass (p 1) b₀ P + _
    rw [ab,t]
    exact le_add_of_nonneg_right v
  · change highMass (p 1) b₀ P + u*lowSum p R P d ≤ P
    rw [ab]
    linarith only [t,j]
  · change P*W ≤ highMass (p 1) b₀ P + u*lowSum p R P d
    rw [ab,r]

end FormalResearch.Discrete.Paths.Fan
