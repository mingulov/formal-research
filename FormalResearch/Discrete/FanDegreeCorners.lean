import FormalResearch.Discrete.FanForestUniversal

/-!
# Why two degrees cannot share their sharp individual losses

The minimizer of each nontrivial polynomial factor is unique
and increases strictly with the number of active leaves.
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


theorem corner_step (hd : 2 ≤ d) : corner d < corner (d+1) := by
  obtain ⟨pn,pl,k⟩ := corner_spec hd
  obtain ⟨un,_,t⟩ := corner_spec (by omega : 2 ≤ d+1)
  have dp : (0:ℝ) < d := by positivity
  have hp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have z := one_add_mul_le_pow (by linarith : -2 ≤ corner d-1) (d-1)
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,add_sub_cancel] at z
  have r : d*corner d ≤ d-1 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    linarith only [mul_le_mul_of_nonneg_left z dp.le,k]
  have e : ((d:ℝ)+1)*corner d < d := by linarith only [r,pl]
  apply lt_of_pow_lt_pow_left₀ d un.le
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ d+1 by positivity)
  rw [Nat.succ_sub_one,Nat.cast_succ] at t
  rw [t]
  have b : corner d ^ d = corner d * corner d ^ (d-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [b,← mul_assoc]
  exact (mul_lt_mul_of_pos_right e (pow_pos pn _)).trans_eq k

theorem corner_strict (hd : 2 ≤ d) (hk : d < k) : corner d < corner k := by
  induction k, hk using Nat.le_induction with
  | base => exact corner_step hd
  | succ k h ih => exact ih.trans (corner_step (by omega))

theorem strict_power_tangent (hd : 2 ≤ d) (u : 0 < x) (v : 0 ≤ y) (e : y ≠ x) :
    (d:ℝ)*x^(d-1)*(y-x) < y^d - x^d := by
  obtain ⟨m,rfl⟩ : ∃ m, d = (m+1)+1 := ⟨d-2,by omega⟩
  have f := tangent u.le v (m+1)
  simp only [Nat.succ_sub_one,Nat.cast_succ] at f ⊢
  have g := mul_le_mul_of_nonneg_left f v
  have k := mul_pos (show 0 < ((m:ℝ)+1)*x^m by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr e))
  simp only [pow_succ] at g ⊢
  linarith only [g,k]

def separateFactor (d : ℕ) := if 2 ≤ d then retained d else 1

theorem separate_pos (d : ℕ) : 0 < separateFactor d := by
  unfold separateFactor
  split
  · exact (retained_spec (by assumption)).1
  · exact zero_lt_one

theorem gap_at_corner (hd : 2 ≤ d) (qn : 0 ≤ q) (ne : q ≠ corner d) :
    separateFactor d < boundaryFactor d q := by
  obtain ⟨u,_,e⟩ := corner_spec hd
  have h := strict_power_tangent hd u qn ne
  rw [e,one_mul] at h
  rw [separateFactor,if_pos hd,boundaryFactor,if_pos hd,retained]
  linarith

theorem separate_lower (d : ℕ) (qn : 0 ≤ q) : separateFactor d ≤ boundaryFactor d q := by
  by_cases hd : 2 ≤ d
  · rcases eq_or_ne q (corner d) with e|e
    · simp [e,separateFactor,boundaryFactor,hd,retained]
    exact (gap_at_corner hd qn e).le
  simp [separateFactor,boundaryFactor,hd]
end FormalResearch.Discrete.Paths.Fan
