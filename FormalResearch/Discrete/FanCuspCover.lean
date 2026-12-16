import FormalResearch.Discrete.PathObstruction
import FormalResearch.Discrete.FanCuspCases

/-!
# The upper capacity of three necessary events
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}

theorem cusp_union {X : Type} [Fintype X] (q : Law V) (F : X → V → Prop)
    (l : ∀ x, q.mass (F x) ≤ C) :
    q.mass (fun w => ∃ x, F x w) ≤ (Fintype.card X:ℝ)*C := by
  refine (Paths.union_mass _ _).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun x _ => l x)

theorem cusp_cover (r : ClusterRows A U W J i j)
    {p : Fin 2 → Law (CuspLetter m)}
    (e : Paths.density p (cuspRel m) = 1/2) (g : Atomic A p (cuspRel m) C)
    (l : ∀ v, brushCol (cuspRel m) (p 1) (cuspCold m v) ≤ L)
    (h : ∀ v, (p 0).p (some v) = β) (k : ∀ v, (p 1).p (some (some v)) = z) :
    1 ≤ C*((m+1)*(2*L)^W.card + (m+1)*(β/(1/2)^U.card)^J.card + m*(2*z)^U.card) := by
  have cp := zero_le_one.trans (cap_ge_one g)
  obtain ⟨ν,f,u⟩ := g
  have a : overlapPins A p ν (1/2) C := by rw [← e];exact u
  let F := fun t => overlapAll W (fun s => cuspRel m (sides s (cuspCold m t)))
  let G := fun t (w : Assignment 2 I (CuspLetter m)) => ∀ k ∈ J, w 0 k = some t
  let H := fun t : Fin m => overlapAll U (fun s : CuspLetter m => s=some (some t))
  have x : ∀ t, ν.mass (F t) ≤ C*(2*L)^W.card := by
    intro t
    let Y := fun s => cuspRel m (sides s (cuspCold m t))
    have v : (p 1).mass Y ≤ L := l t
    refine (overlap_left a (by norm_num) (by norm_num) W Y).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg ((p 1).mass_nonneg Y) (by norm_num)) (by linarith only [v]) _) cp
  have y : ∀ t, ν.mass (G t) ≤ C*(β/(1/2)^U.card)^J.card := by
    intro t
    exact (gauge_pin (cluster_repeats r) a (by norm_num) (some t)).trans (by rw [h])
  have w : ∀ t, ν.mass (H t) ≤ C*(2*z)^U.card := by
    intro t
    refine (overlap_left a (by norm_num) (by norm_num) U
      (fun s => s=some (some t))).trans ?_
    rw [Law.mass_single,k,show z/(1/2)=2*z by ring]
  have b := overlap_three ν (fun w => ∃ t, F t w) (fun w => ∃ t, G t w)
    (fun w => ∃ t, H t w) (fun w q => cusp_cases r w (f w q))
  have c := b.trans (add_le_add (add_le_add (cusp_union ν F x) (cusp_union ν G y))
    (cusp_union ν H w))
  rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at c
  linarith only [c]

end FormalResearch.Discrete.Paths.Fan
