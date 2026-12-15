import FormalResearch.Discrete.FanSensitivityStar

/-!
# An explicit fixed-density Lipschitz bound

One-direction edited relation mass, measured under the given
priors, controls the absolute change in logarithmic price.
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

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


theorem copies_charge (hd : 2 ≤ d) (P : ℝ) :
    editCharge (starCopies 1 d) P = (d:ℝ) * (P^2)⁻¹ := by
  have t (v : Fin 1 × Fin d) : edgeCost (starCopies 1 d) v = 2 := by
    have r := one_copy (show 0 < d by omega)
    rw [edgeCost,active_price_sum r]
    · simp
    · exact singleton_subset_iff.mpr (mem_singleton.mpr (congrArg Sum.inl (Subsingleton.elim v.1 0)))
    exact singleton_subset_iff.mpr ((child_iff _ _ _).mpr
      (mem_row.mpr ⟨v,rfl,congrArg Sum.inl (Subsingleton.elim v.1 0)⟩))
  simp [editCharge,t]

theorem log_floor_diff (hp : 0 < P) (l : P ≤ x) (r : P ≤ y) :
    |log x - log y| ≤ P⁻¹ * |x-y| := by
  have f {a b : ℝ} (n : 0 < a) (k : P ≤ b) : log a - log b ≤ P⁻¹ * |a-b| := by
    have m := hp.trans_le k
    rw [← log_div n.ne' m.ne']
    refine (log_le_sub_one_of_pos (div_pos n m)).trans ?_
    rw [div_sub_one m.ne',inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) m.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hp k)
  exact abs_sub_le_iff.mpr ⟨f (hp.trans_le l) r,by rw [abs_sub_comm]; exact f (hp.trans_le r) l⟩

def editRate (d : ℕ) (P : ℝ) := loss d * (d:ℝ) * (P^2)⁻¹

theorem tariff_edit (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (e' : Paths.density p R' = P) :
    |logTariff d p R - logTariff d p R'| ≤
      editRate d P * Paths.density p (fun z => R z ∧ ¬R' z) := by
  have h := edit_distance (A:=starCopies 1 d) hp e e'
  rw [copies_charge hd] at h
  have k := log_floor_diff (retained_spec hd).1
    (star_copy_value hd hp pl e).1 (star_copy_value hd hp pl e').1
  rw [logTariff,logTariff,neg_sub_neg,abs_sub_comm]
  exact (k.trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (retained_spec hd).1.le))).trans_eq
    (by rw [editRate,loss]; ring)
end FormalResearch.Discrete.Paths.Fan
