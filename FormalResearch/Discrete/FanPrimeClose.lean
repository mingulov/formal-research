import FormalResearch.Discrete.FanPrimeJoint

/-!
# Two neighboring profiles on the same number of vertices

Compare (d,d+2) with (d+1,d+1). Both have two centers
and 2d+2 leaves. Their difference in inverse binary price
is exactly (4/81)(2/3)^d.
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



def binaryResponse (D : Pattern 2 I E) := (pointPrice D (uniformPair Bool) binary)⁻¹

theorem binary_one (h : 2 ≤ d) :
    binaryResponse (starCopies 1 d) = 2/3*(1+(2/3)^d) := by
  rw [binaryResponse,probe_star h,inv_div,div_pow]
  unfold forkDen forkNum plusTerm
  push_cast
  rw [pow_succ]
  field_simp

theorem binary_two (h : 2 ≤ d) (t : 2 ≤ k) :
    binaryResponse (profilePair d k) = 2/3*(1+(2/3)^d)*(2/3*(1+(2/3)^k)) := by
  rw [binaryResponse,pair_product h t (by norm_num) (by norm_num) probe_density,mul_inv,
    ← binary_one h,← binary_one t]
  rfl

theorem binary_close (h : 2 ≤ d) :
    binaryResponse (profilePair d (d+2)) - binaryResponse (profilePair (d+1) (d+1)) =
      4/81 * (2/3)^d := by
  rw [binary_two h (by omega),binary_two (by omega) (by omega),pow_add,pow_add]
  ring

theorem active_close (h : 2 ≤ d) :
    activeSize (profilePair d (d+2)) = 2*d+4 ∧
    activeSize (profilePair (d+1) (d+1)) = 2*d+4 ∧
    ¬sameBranches (profilePair d (d+2)) (profilePair (d+1) (d+1)) := by
  rw [pair_size h (by omega),pair_size (by omega) (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro t
  have a : DisjointStars (profilePair d (d+2)) := profile_forest _
  have b : DisjointStars (profilePair (d+1) (d+1)) := profile_forest _
  have f := binary_close h
  rw [binaryResponse,binaryResponse,(binary_decodes a b).mpr t,sub_self] at f
  exact (by positivity : 0 < (4/81:ℝ)*(2/3)^d).ne f
end FormalResearch.Discrete.Paths.Fan
