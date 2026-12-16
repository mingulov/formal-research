import FormalResearch.Discrete.FanPrimeClose

/-!
# Exponential precision is also necessary

The very same neighboring profiles are close under the
fixed-margin contrast. With the spacing bounds this pins
the bit order for bounded absolute observation errors.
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



theorem ratio_single_window (h : 2 ≤ d) (t : d ≤ k) :
    1 ≤ ratioResponse (starCopies 1 k) ∧
    ratioResponse (starCopies 1 k) ≤ 1 + (4/9)^d := by
  have a : (0:ℝ) < 2/3 + (4/9)^k := by positivity
  have b : (4/9:ℝ)^k ≤ (4/9:ℝ)^d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) t
  rw [ratioResponse,ratio_value _ (h.trans t),ratio_value _ (h.trans t),inv_div_inv]
  simp only [ratioOffer,if_true,Bool.false_eq_true,if_false,one_mul]
  rw [le_div_iff₀ a,div_le_iff₀ a]
  constructor
  · linarith only [show (0:ℝ) < (4/9)^k by positivity]
  linarith only [b,show (0:ℝ) < (4/9)^k by positivity,
    show (0:ℝ) < (4/9)^k * (4/9)^d by positivity]

theorem ratio_two_window (h : 2 ≤ d) (t : d ≤ k) (s : d ≤ m) :
    1 ≤ ratioResponse (profilePair k m) ∧
    ratioResponse (profilePair k m) ≤ 1 + 3*(4/9)^d := by
  have g : ratioResponse (profilePair k m) =
      ratioResponse (starCopies 1 k) * ratioResponse (starCopies 1 m) := by
    rw [ratioResponse,pair_product (h.trans t) (h.trans s) (by norm_num)
      (by norm_num) (ratio_density false),pair_product (h.trans t) (h.trans s) (by norm_num)
      (by norm_num) (ratio_density true),mul_div_mul_comm]
    rfl
  rw [g]
  obtain ⟨a,b⟩ := ratio_single_window h t
  obtain ⟨u,v⟩ := ratio_single_window h s
  refine ⟨one_le_mul_of_one_le_of_one_le a u,(mul_le_mul b v (by linarith only [u])
    (by positivity)).trans ?_⟩
  have x : (4/9:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith only [mul_le_of_le_one_right (by positivity : 0 ≤ (4/9:ℝ)^d) x]

theorem ratio_close (h : 2 ≤ d) :
    |ratioResponse (profilePair d (d+2)) - ratioResponse (profilePair (d+1) (d+1))| ≤
      3 * (4/9)^d := by
  obtain ⟨a,b⟩ := ratio_two_window h (le_refl d) (show d ≤ d+2 by omega)
  obtain ⟨u,v⟩ := ratio_two_window h (Nat.le_succ d) (Nat.le_succ d)
  exact abs_sub_le_iff.mpr ⟨by linarith only [b,u],by linarith only [a,v]⟩
end FormalResearch.Discrete.Paths.Fan
