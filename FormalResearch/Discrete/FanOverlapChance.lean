import FormalResearch.Discrete.FanOverlapHigh

/-!
# A large common neighbourhood seen from the earlier side
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapChance (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (b : ℕ) (S : Finset I) (u : I → V) :=
  (p 0).mass (overlapGood p R θ P b S u)

theorem overlap_chance_avg (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (b : ℕ) (S : Finset I) (q : I → Law V) :
    (block q).av (overlapChance p R θ P b S) =
      (p 0).av (fun y => if overlapCut θ P b (brushCol R (p 1) y) then
        (block q).av (overlapProd S (fun x => brushMark R x y)) else 0) := by
  unfold overlapChance Law.mass
  rw [Law.av_comm]
  apply Law.av_congr
  intro y _
  by_cases a : overlapCut θ P b (brushCol R (p 1) y)
  · rw [if_pos a]
    apply Law.av_congr
    intro u _
    by_cases g : ∀ k ∈ S, R (sides (u k) y)
    · rw [if_pos (show overlapGood p R θ P b S u y from ⟨a,g⟩)]
      exact (prod_eq_one (fun k hk => by simp [brushMark,g k hk])).symm
    rw [if_neg (fun h => g h.2)]
    push Not at g
    obtain ⟨k,h,n⟩ := g
    exact (prod_eq_zero h (by simp [brushMark,n])).symm
  simp [overlapGood,a,Law.av_const]

theorem overlap_chance_full (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (b : ℕ) (S : Finset I) :
    (iid I (p 1)).av (overlapChance p R θ P b S) = overlapMoment p R θ P b S.card := by
  rw [iid,overlap_chance_avg]
  simp only [overlap_prod_avg,prod_const,overlapMoment,brushCol]
  rfl

theorem overlap_chance_pay (n : 1 ≤ b) (s : S.card ≤ b) (w : 0 < θ) (l : θ ≤ 1/2)
    (hp : 0 < P) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(S ∩ T 1).card * (block (brushPinned p T z 1)).av (overlapChance p R θ P b S) ≤
    2 * overlapMoment p R θ P b S.card := by
  rw [overlap_chance_avg,overlapMoment,← Law.av_scale,← Law.av_scale]
  apply Law.av_le
  intro y
  split
  · rename_i g
    have a := overlap_prod_bound p S (fun x => brush_mark_nn R x y)
      (fun x => brush_mark_one R x y) T z
    exact (mul_le_mul_of_nonneg_left a (by positivity)).trans
      (overlap_shift n w l hp g (card_le_card inter_subset_left) s)
  simp

end FormalResearch.Discrete.Paths.Fan
