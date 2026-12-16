import FormalResearch.Discrete.FanClusterCover

/-!
# Removing finite alphabet collisions in the shared-site test
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
/-- A necessary condition at a single density. Alphabet sizes grow only
inside the proof, after the pattern and all scalar parameters are fixed. -/
theorem cluster_test (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (g : AtDensity A P C)
    (l : L ≤ 1) (hh : 0 < h) (hl : h ≤ 1) (o : 1 ≤ L+h)
    (n : 0 ≤ β) (b : β ≤ 1) (d : 0 ≤ D) (dl : D ≤ h) (e : (1-β)*L+β*D = P) :
    1 ≤ C * ((L/P)^W.card + (L+h-1)/P +
      (h*(D/h)^J.card)^U.card*β^J.card / P^(U.card*J.card+U.card)) := by
  let q := overlapEarlier L h l hl o
  let u := coin (D/h) (div_nonneg d hh.le) ((div_le_one hh).mpr dl)
  let v := coin β n b
  have a : q.mass (fun r => r ≠ 2) = L := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  have f : q.mass (fun r => r ≠ 1) = h := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (2:Fin 3) ≠ 1 by decide]
  have t : Tendsto shortfall atTop (𝓝 0) := by
    have z : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ => 1/(2*(n:ℝ))) atTop (𝓝 0)
    simp only [one_div]
    exact (z.const_mul_atTop (by norm_num : (0:ℝ) < 2)).inv_tendsto_atTop
  have w := (((t.const_mul ((J.card:ℝ)^2)).add_const
    ((h*(D/h)^J.card)^U.card*β^J.card)).div_const (P^(U.card*J.card+U.card))
    |>.const_add ((L/P)^W.card + (L+h-1)/P)).const_mul C
  simp only [mul_zero,zero_add] at w
  apply ge_of_tendsto w
  filter_upwards [eventually_ge_atTop 1] with m hm
  let : NeZero m := ⟨by omega⟩
  have pe : Paths.density (sides (clusterEarlier m q u) (marked m v)) clusterRel = P := by
    rw [cluster_density,a,f]
    change (1-β)*L+β*(h*(D/h)) = P
    rwa [mul_div_cancel₀ _ hh.ne']
  have s := cluster_cover r ne hj hi hw hp pe (g _ _ pe)
  rw [a,f] at s
  exact s

end FormalResearch.Discrete.Paths.Fan
