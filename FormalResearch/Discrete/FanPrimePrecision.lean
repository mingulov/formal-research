import FormalResearch.Discrete.FanPrimeSize

/-!
# Exact reduced numerator for the OR probe

The numerator carries the entire active size. Consequently
the inverse price for size at most N lies on a fixed grid
of mesh 3 to the power −N.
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


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



theorem fork_denom_le (h : 2 ≤ d) : forkDen d ≤ 3^(d+1) := by
  unfold forkDen plusTerm
  have t : 2*2^d ≤ 3^d := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)
  rw [pow_succ]
  omega

theorem fork_coprime (h : 2 ≤ d) : ¬3 ∣ forkDen d :=
  Nat.prime_three.not_dvd_mul (by decide)
    (fun z => (by decide : ¬5 ≤ 3) (plus_large Nat.prime_three (by omega) z))

theorem binary_reduced (g : DisjointStars D) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 3^activeSize D ∧ (3^activeSize D).Coprime b ∧
      pointPrice D (uniformPair Bool) binary = (3:ℝ)^activeSize D / b := by
  let m := largestBranch D
  refine ⟨tokenProduct forkDen (degreeCount D) (m+1),
    token_pos (fun i h => (fork_ladder.1 i h).2) _ _,
    active_height (D:=D) (m:=m) le_rfl (fun _ => fork_denom_le),?_,?_⟩
  · exact Nat.Coprime.pow_left _ (Nat.prime_three.coprime_iff_not_dvd.mpr
      (token_coprime Nat.prime_three _ (fun j h _ => fork_coprime h)))
  rw [binary_profile (m:=m) g le_rfl,reading_ratio]
  unfold forkNum
  rw [active_tokens D (show largestBranch D ≤ m from le_rfl)]
  push_cast
  rfl

theorem binary_grid (g : DisjointStars D) (h : activeSize D ≤ n) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 3^n ∧
      (pointPrice D (uniformPair Bool) binary)⁻¹ = (a:ℝ) / 3^n := by
  obtain ⟨b,t,v,_,f⟩ := binary_reduced g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨b*3^k,by positivity,by rw [pow_add]; exact Nat.mul_le_mul_right _ v,?_⟩
  rw [f,inv_div,pow_add]
  push_cast
  field_simp
end FormalResearch.Discrete.Paths.Fan
