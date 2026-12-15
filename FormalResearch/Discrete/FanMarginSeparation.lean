import FormalResearch.Discrete.FanMarginPower

/-!
# No constant margin-only approximation below the switch

For every feasible density below the cutoff there are two fixed
unweighted matrices. On t disjoint stars the ratio of their best
prices grows at least exponentially, despite identical margins.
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


theorem uniform_separation {P : ℚ} (hd : 2 ≤ d) (hp : 0 < (P:ℝ))
    (pl : (P:ℝ) < 1) (f : ¬FullMixed d P) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
      let p := fun _ : Fin 2 => uniform X
      Paths.density p R = (P:ℝ) ∧ Paths.density p S = (P:ℝ) ∧ rowMass p R = rowMass p S ∧
        columnMass p R = columnMass p S ∧
        ∃ A B : ℝ, 1 ≤ A ∧ A < B ∧ ∀ t : ℕ, Atomic (starCopies t d) p S (A^t) ∧
          ∀ C, Atomic (starCopies t d) p R C → B^t ≤ C := by
  obtain ⟨q,r⟩ := rational_room hd hp pl f
  obtain ⟨τ,g,k⟩ := rational_margin (i:=()) (m:=fun _ => d) hp hd r
  obtain ⟨u,s⟩ := rational_slots (mul_pos hp r.1) ((mul_lt_of_lt_one_right hp r.2.1).trans pl)
  obtain ⟨e,e',_⟩ := matched_six g s r.2.2.2.2.1
  obtain ⟨X,_,_,a,b⟩ := clone_pair (clone_six g s)
  let p := fun _ : Fin 2 => uniform X
  let R (z : Fin 2 → X) := predicateSix blockSix (act a z)
  let S (z : Fin 2 → X) := predicateSix spreadSix (act a z)
  have w := power_gap (d:=d) (q:=q) (a:=universalShare P q) (P:=P)
    (τ:=τ) (u:=u)
  have h := k () hd r.2.2.2.2.2
  have n := block_offer_pos d g s r.1
  have t := offer_gap hd g s
  refine ⟨X,inferInstance,inferInstance,R,S,?_,?_,?_,?_,_,_,
    ?_,(inv_lt_inv₀ (n.trans t) n).mpr t,?_⟩
  · unfold R
    rw [coarse_density,b]; exact e
  · unfold S
    rw [coarse_density,b]; exact e'
  · funext i
    unfold R S
    rw [cloned_row,cloned_row,b,(equal_rows s _).1]
  · funext i
    unfold R S
    rw [cloned_column,cloned_column,b,equal_columns g]
  · simpa only [pow_one] using cap_ge_one (w 1 hd pl r g s h).1
  intro m
  obtain ⟨l,v⟩ := w m hd pl r g s h
  constructor
  · have j := clone_iff (A:=starCopies m d)
      (C:=((spreadOffer d P q (universalShare P q) τ u)⁻¹ ^ m)) p a (predicateSix spreadSix)
      (by unfold p; rw [b,e']; exact hp)
    unfold p at j
    rw [b] at j
    exact j.mpr l
  intro C y
  have j := coarse_atomic p a (predicateSix blockSix) y
  unfold p at j
  rw [b] at j
  exact v C j
end FormalResearch.Discrete.Paths.Fan
