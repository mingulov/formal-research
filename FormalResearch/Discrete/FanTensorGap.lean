import FormalResearch.Discrete.FanTensorValue

/-!
# Lifting strict savings across heterogeneous components

At two row degrees, nonselected components all reach the matching
binary baseline. A strict gain at just one star therefore survives
in the forest, no matter what its other degrees are.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}


theorem strict_gain (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : TwoDegrees p R (P*q)) (l : q ≤ 1)
    (a : Atomic (crop D (children D i)) p R C)
    (b : C < (orValue (children D i).card P q)⁻¹) :
    ∃ c, Atomic D p R c ∧ c < (forestValue D P q)⁻¹ := by
  let cost (j : I) := if j = i then C else (orValue (children D j).card P q)⁻¹
  have v (j) : Atomic (crop D (children D j)) p R (cost j) := by
    by_cases h : j = i
    · subst j
      simpa only [cost,if_true] using a
    simp only [cost,if_neg h,← two_degree_floor hp pl e t l]
    exact each_star g hp pl e _
  refine ⟨_,atomic_paste g hp pl e v,?_⟩
  rw [forestValue,← prod_inv_distrib]
  refine prod_lt_prod (fun j _ => zero_lt_one.trans_le (cap_ge_one (v j))) ?_
    ⟨i,mem_univ _,by simpa only [cost,if_true] using b⟩
  intro j _
  by_cases h : j = i
  · subst j; simpa only [cost,if_true] using b.le
  simp only [cost,if_neg h,le_refl]

theorem crossing_gain (g : DisjointStars D) (hd : 2 ≤ (children D i).card)
    (hp : 0 < P) (pl : P < 1) (r : Room (children D i).card P q (universalShare P q))
    {β : Law (Fin 4)} (s : β.mass sideA = P*q) (t : β.mass sideB = P*q)
    (n : 0 < β.p 1) (v : Paths.density (sides (earlyFour hp r) β) (predicateFour crossed) = P) :
    ∃ c, Atomic D (sides (earlyFour hp r) β) (predicateFour crossed) c ∧
      c < (forestValue D P q)⁻¹ := by
  have w : TwoDegrees (sides (earlyFour hp r) β) (predicateFour crossed) (P*q) := by
    intro x _
    have a := (rows_four β s t x).2
    by_cases h : x=0
    · exact Or.inl (a.trans (if_pos h))
    exact Or.inr (a.trans (if_neg h))
  have b := branch_rect g (show (children D i).Nonempty from card_pos.mp (by omega))
  obtain ⟨m,h⟩ := enhanced_gt hp r n
  refine strict_gain g hp pl v w r.2.1.le
    (star_prepaid b hp pl (m.trans h) v (crossing_prepaid hd hp pl r s t)) ?_
  exact (inv_lt_inv₀ (m.trans h) (orValue_pos _ hp pl r.1.le r.2.1.le)).mpr
    ((or_bound hd P q).trans_lt h)
end FormalResearch.Discrete.Paths.Fan
