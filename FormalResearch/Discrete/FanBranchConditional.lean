import FormalResearch.Discrete.FanBranchRestrict

/-!
# No savings from correlations between components

Condition on an arbitrary pin on future components. The rescaled
conditional law still obeys all current-component tests. A sharp
component lower bound therefore divides the remaining spending cap.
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


theorem conditional_star (g : DisjointStars D) (n : i ∉ S) (h : (children D i).Nonempty)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (u : ∀ z, 0 < ν.p z → fits D R z) (v : ReservedBound D S p P C ν)
    (r : reserve D (insert i S) T) (x : Assignment 2 I V) (b : 0 < ν.mass (pin T x)) :
    Atomic (crop D (children D i)) p R
      (C * (Paths.prior p).mass (pin T x) / (P^Paths.price (paths D) T * ν.mass (pin T x))) := by
  refine branch_restrict (ν:=restrictLaw ν (pin T x)) g h hp pl e
    (fun z hz => u z ((restrict_pos b z).mp hz).1) ?_
  intro K k y
  obtain ⟨s,t⟩ := reserve_next g n r k
  have a := extend_reserved v (fun j hj => r j (mem_insert_of_mem hj)) s t x y
  rw [← restrict_mass ν b] at a
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (pow_pos hp _) b)]
  exact le_trans (le_of_eq (by ring)) a

theorem reserve_divide (g : DisjointStars D) (n : i ∉ S)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (u : ∀ z, 0 < ν.p z → fits D R z) (v : ReservedBound D S p P C ν)
    (w : 0 < W) (l : ∀ c, Atomic (crop D (children D i)) p R c → W ≤ c) :
    ReservedBound D (insert i S) p P (C / W) ν := by
  intro T r x
  have a := v T (fun j hj => r j (mem_insert_of_mem hj)) x
  rw [div_mul_eq_mul_div,le_div_iff₀ w]
  by_cases h : (children D i).Nonempty
  · rcases (ν.mass_nonneg (pin T x)).eq_or_lt with b|b
    · rw [← b,mul_zero,zero_mul]
      rwa [← b,mul_zero] at a
    have q := l _ (conditional_star g n h hp pl e u v r x b)
    rw [le_div_iff₀ (mul_pos (pow_pos hp _) b),mul_comm W] at q
    exact q
  have q := each_star g hp pl e i
  rw [floor_small pl e (by simp [not_nonempty_iff_eq_empty.mp h]),inv_one] at q
  exact (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg hp.le _) (Law.mass_nonneg _ _)) (l _ q)).trans a
end FormalResearch.Discrete.Paths.Fan
