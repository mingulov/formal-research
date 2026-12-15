import FormalResearch.Discrete.FanPrimePrecision

/-!
# How many bits are sufficient?

A common denominator separates inverse OR prices. The
contrast needs no common denominator: two heights bounded
by B directly separate unequal rational values by 1/B².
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



theorem integer_gap {a b : ℕ} (h : (a:ℝ) ≠ b) : 1 ≤ |(a:ℝ)-b| := by
  have t : (a:ℤ)-(b:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  exact_mod_cast Int.one_le_abs t

theorem binary_spacing (g : DisjointStars D) (g' : DisjointStars D')
    (h : activeSize D ≤ n) (h' : activeSize D' ≤ n) (u : ¬sameBranches D D') :
    1/(3:ℝ)^n ≤ |(pointPrice D (uniformPair Bool) binary)⁻¹ -
      (pointPrice D' (uniformPair Bool) binary)⁻¹| := by
  obtain ⟨a,_,_,e⟩ := binary_grid g h
  obtain ⟨b,_,_,f⟩ := binary_grid g' h'
  have t : (a:ℝ) ≠ b := by
    intro w
    exact u ((binary_decodes g g').mp (inv_injective (e.trans (by rw [w,f]))))
  rw [e,f,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^n)]
  exact div_le_div_of_nonneg_right (integer_gap t) (by positivity)

def hasHeight (x : ℝ) (N : ℕ) :=
  ∃ a b : ℕ, 0 < b ∧ b ≤ N ∧ a ≤ N ∧ x = (a:ℝ)/b

theorem height_spacing (a : hasHeight x n) (b : hasHeight y n) (w : x ≠ y) :
    1/(n:ℝ)^2 ≤ |x-y| := by
  obtain ⟨k,i,h,l,_,rfl⟩ := a
  obtain ⟨u,j,v,s,_,rfl⟩ := b
  have p : 0 < (i:ℝ) := by positivity
  have q : 0 < (j:ℝ) := by positivity
  have z : ((k*j:ℕ):ℝ) ≠ ((i*u:ℕ):ℝ) := by
    push_cast
    rw [mul_comm (i:ℝ) (u:ℝ)]
    exact mt (div_eq_div_iff p.ne' q.ne').mpr w
  have t := integer_gap z
  push_cast at t
  rw [div_sub_div _ _ p.ne' q.ne',abs_div,abs_of_pos (mul_pos p q),sq]
  exact div_le_div₀ (abs_nonneg _) t (mul_pos p q) (mul_le_mul (Nat.cast_le.mpr l)
    (Nat.cast_le.mpr s) q.le (by positivity))
end FormalResearch.Discrete.Paths.Fan
