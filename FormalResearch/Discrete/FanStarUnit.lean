import FormalResearch.Discrete.FanStarCopies

/-!
# A forest is free exactly when its largest star is free

The statement fixes the relation and both priors. A single
largest component certifies necessity, and restriction to smaller
stars followed by pasting proves sufficiency.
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

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}
variable {J' U' : Finset I'} {i' : I'} {B' T' : Scope 2 I'} {f : Fin 2 → I' → I}


theorem forest_unit_at (g : DisjointStars D) (hd : 2 ≤ d) (v : largestBranch D = d)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    Atomic D p R 1 ↔ Atomic (starCopies 1 d) p R 1 := by
  have n : 0 < Paths.density p R := hp.trans_eq e.symm
  have r := one_copy (show 0 < d by omega)
  constructor
  · rintro ⟨ν,u,w⟩
    have j : (univ : Finset I).Nonempty := by
      by_contra z
      simp [largestBranch,not_nonempty_iff_eq_empty.mp z] at v
      omega
    obtain ⟨i,_,h⟩ := exists_mem_eq_sup univ j (fun i => (children D i).card)
    have b : d = (children D i).card := v.symm.trans h
    have a : (children D i).Nonempty := card_pos.mp (by omega)
    apply star_mono (branch_rect g a) r (by rw [copies_active]; exact b.le) n
    exact branch_restrict g a hp pl e u (fun K _ x => e ▸ w K x)
  intro k
  have l (i : I) : Atomic (crop D (children D i)) p R 1 := by
    by_cases h : 2 ≤ (children D i).card
    · have a := branch_rect g (i:=i) (card_pos.mp (by omega))
      apply star_mono r a _ n k
      rw [copies_active,← v]
      exact le_sup (f:=fun i => (children D i).card) (mem_univ i)
    have t := each_star g hp pl e i
    rwa [floor_small pl e h,inv_one] at t
  simpa using atomic_paste (cost:=fun _ => 1) g hp pl e l

theorem copies_unit_at (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (w : Atomic (starCopies 1 d) p R 1) (t : ℕ) :
    Atomic (starCopies t d) p R 1 := by
  obtain ⟨B,h,k⟩ := copies_exact hd hp pl e
  have y := (k 1 1).mp w
  rw [pow_one] at y
  exact (k t 1).mpr (pow_le_one₀ (zero_le_one.trans h) y)

theorem copies_positive_at (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (w : ¬Atomic (starCopies 1 d) p R 1) :
    ∃ B, 1 < B ∧ ∀ t : ℕ, ∀ C, Atomic (starCopies t d) p R C ↔ B^t ≤ C := by
  obtain ⟨B,_,k⟩ := copies_exact hd hp pl e
  rw [k 1 1,pow_one] at w
  exact ⟨B,lt_of_not_ge w,k⟩
end FormalResearch.Discrete.Paths.Fan
