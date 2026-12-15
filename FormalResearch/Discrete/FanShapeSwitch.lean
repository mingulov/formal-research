import FormalResearch.Discrete.FanTwinBound

/-!
# Exactly when row degrees determine the individual price

Below the switch two relations can disagree at the very same cap,
with the same pair of positive four-letter priors and identical
row masses, not just identical densities or unordered degree lists.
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


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


theorem early_full (hp : 0 < P) (g : Room d P q a) (j : Fin 4) :
    0 < (earlyFour hp g).p j := by
  have n := g.2.2.1
  have b := g.2.2.2.1
  fin_cases j
  · exact n
  · exact half_pos hp
  · change 0 < (1-a)/2; linarith
  · change 0 < (1-a-P)/2; linarith

theorem late_full (hp : 0 < P) (pl : P < 1) (qn : 0 < q) (ql : q < 1) (j : Fin 4) :
    0 < (lateFour hp pl qn ql).p j := by
  have n := mul_pos hp qn
  have b := sub_pos.mpr ((mul_le_of_le_one_right hp.le ql.le).trans_lt pl)
  fin_cases j
  · exact pow_pos n 2
  · exact mul_pos n b
  · exact mul_pos n b
  · exact pow_pos b 2

theorem same_rows_gap (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (f : ¬FullMixed J.card P) :
    ∃ p : Fin 2 → Law (Fin 4), ∃ C : ℝ,
      (∀ j v, 0 < (p j).p v) ∧
      Paths.density p (predicateFour aligned) = P ∧
      Paths.density p (predicateFour crossed) = P ∧
      rowMass p (predicateFour aligned) = rowMass p (predicateFour crossed) ∧
      Atomic D p (predicateFour crossed) C ∧ ¬Atomic D p (predicateFour aligned) C := by
  obtain ⟨q,g⟩ := room_exists hd hp pl f
  let β := lateFour hp pl g.1 g.2.1
  let p := sides (earlyFour hp g) β
  obtain ⟨s,t,n⟩ := late_prob hp pl g.1 g.2.1
  have z : rowMass p (predicateFour aligned) = rowMass p (predicateFour crossed) := by
    funext j
    exact (rows_four β s t j).1.trans (rows_four β s t j).2.symm
  obtain ⟨e,b⟩ := aligned_bound r hd hp pl g s
  have v : Paths.density p (predicateFour crossed) = P := by
    rw [← row_mean]
    change (p 1).av (rowMass p (predicateFour crossed)) = P
    rw [← z]
    exact (row_mean p _).trans e
  obtain ⟨w,h⟩ := enhanced_gt hp g n
  refine ⟨p,(enhanced J.card P q (universalShare P q) β)⁻¹,?_,e,v,z,
    star_prepaid r hp pl (w.trans h) v (crossing_prepaid hd hp pl g s t),?_⟩
  · intro j x
    fin_cases j
    · exact late_full hp pl g.1 g.2.1 _
    · exact early_full hp g _
  · intro k
    exact ((inv_lt_inv₀ (w.trans h) w).mpr h).not_ge (b _ k)

def DeterminedByRows (D : Pattern 2 I E) (P : ℝ) :=
  ∀ (V : Type) [Fintype V] (p : Fin 2 → Law V) (R S : (Fin 2 → V) → Prop),
    Paths.density p R = P → Paths.density p S = P → rowMass p R = rowMass p S →
      ∀ C : ℝ, Atomic D p R C ↔ Atomic D p S C

theorem determined_iff (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1) :
    DeterminedByRows D P ↔ FullMixed J.card P := by
  constructor
  · intro h
    by_contra v
    obtain ⟨p,C,_,a,b,e,t,n⟩ := same_rows_gap r hd hp pl v
    exact n ((h _ p _ _ a b e C).mpr t)
  intro f V _ p R S a b e C
  rw [clipped_exact r hd hp pl f a,clipped_exact r hd hp pl f b,rowValue,rowValue,e]

theorem fork_shape_switch (hp : 0 < P) (pl : P < 1) :
    DeterminedByRows (biclique 1 2) P ↔ 1-P ≤ P^2 := by
  obtain ⟨U,J,r,h,d⟩ := biclique_spec (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  rw [determined_iff r d.ge hp pl,← exact_by_rows_iff r d.ge hp pl,d,fork_switch hp pl]
end FormalResearch.Discrete.Paths.Fan
