import FormalResearch.Discrete.FanPrimeSpacing

/-!
# The fixed-margin contrast has linear bit height

Both natural products before cancellation have at most
exponential size in the active vertex count.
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



def ratioResponse (D : Pattern 2 I E) :=
  pointPrice D ratioLaws (ratioRule false) / pointPrice D ratioLaws (ratioRule true)

theorem ratio_short (h : 2 ≤ d) :
    contrastNum d ≤ 9^(d+1) ∧ contrastDen d ≤ 9^(d+1) := by
  let k := 2*d-2
  have t := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have y : 9^(d+1) = 3^k * 81 := by
    rw [show 9=(3:ℕ)^2 by decide,← pow_mul,show 2*(d+1)=k+4 by unfold k; omega,pow_add]
    rfl
  change 3*(3^k+2^k) ≤ _ ∧ 3^(2*d-1)+2^(2*d-1) ≤ _
  rw [y,show 2*d-1=k+1 by unfold k; omega,pow_succ,pow_succ]
  constructor <;> omega

theorem ratio_height (g : DisjointStars D) (h : activeSize D ≤ n) :
    hasHeight (ratioResponse D) (9^n) := by
  have a : largestBranch D ≤ largestBranch D := le_rfl
  have t := Nat.pow_le_pow_right (by decide : 0 < 9) h
  refine ⟨_,_,token_pos (fun _ u => (contrast_ladder.1 _ u).2) (degreeCount D)
    (largestBranch D+1),(active_height a (fun _ u => (ratio_short u).2)).trans t,
    (active_height a (fun _ u => (ratio_short u).1)).trans t,?_⟩
  rw [ratioResponse,ratio_profile g a,reading_ratio]

theorem ratio_spacing (g : DisjointStars D) (g' : DisjointStars D')
    (h : activeSize D ≤ n) (h' : activeSize D' ≤ n) (u : ¬sameBranches D D') :
    1/(81:ℝ)^n ≤ |ratioResponse D - ratioResponse D'| := by
  have a : largestBranch D ≤ max (largestBranch D) (largestBranch D') := le_max_left _ _
  have b : largestBranch D' ≤ max (largestBranch D) (largestBranch D') := le_max_right _ _
  have v : ratioResponse D ≠ ratioResponse D' := by
    rw [ratioResponse,ratioResponse,ratio_profile g a,ratio_profile g' b,
      Ne,reading_histogram a b contrast_ladder]
    exact u
  have s := height_spacing (ratio_height g h) (ratio_height g' h') v
  push_cast at s
  rw [← pow_mul,mul_comm n 2,pow_mul,show (9:ℝ)^2=81 by norm_num] at s
  exact s
end FormalResearch.Discrete.Paths.Fan
