import FormalResearch.Discrete.FanTailRatio

/-!
# The lattice obstruction for square uniform tests

A low row misses at least one entry. Its mass is below
the global average by at least 1/n². Keeping both integer
constraints gives the exact attainable low ratio.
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



def widthQ (n : ℝ) := n*(n-1)/(n*(n-1)+1)
def widthTop (n : ℝ) := 1+(n-1)^2/n
def widthBound (n : ℝ) (d : ℕ) := min (widthTop n) (1+(n-1)*widthQ n ^ d)

theorem width_range (v : 1 ≤ x) :
    0 ≤ widthQ x ∧ widthQ x < 1 ∧ 1 ≤ widthTop x := by
  have n := zero_lt_one.trans_le v
  have h := mul_nonneg n.le (sub_nonneg.mpr v)
  unfold widthQ widthTop
  exact ⟨div_nonneg h (by positivity),(div_lt_one (by positivity)).mpr (by linarith),
    le_add_of_nonneg_right (by positivity)⟩

theorem width_low [Nonempty V] (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) (i : V)
    (u : rowMass (uniformPair V) R i < P) :
    rowMass (uniformPair V) R i ≤ (Fintype.card V - 1:ℝ)/Fintype.card V ∧
    rowMass (uniformPair V) R i/P ≤ widthQ (Fintype.card V) := by
  let n := Fintype.card V
  have t : 0 < (n:ℝ) := by unfold n; positivity
  let a := Fintype.card { y // hit R y i }
  have x : rowMass (uniformPair V) R i = (a:ℝ)/n := mass_uniform _
  rw [x] at u ⊢
  have f : a < n := Nat.cast_lt.mp ((div_lt_one t).mp (u.trans pl))
  have g : (a:ℝ)+1 ≤ n := by exact_mod_cast f
  refine ⟨div_le_div_of_nonneg_right (show (a:ℝ) ≤ (n:ℝ)-1 by linarith) t.le,?_⟩
  have k : ((occupied R).card:ℝ) = P*n^2 := (uniform_count R).trans (by rw [e])
  have y : a*n < (occupied R).card := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [k,Nat.cast_mul,sq,← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ t).mp u) t
  have w : (a:ℝ)*n+1 ≤ P*n^2 := by rw [← k]; exact_mod_cast y
  have l : (a:ℝ) ≤ ((n:ℝ)-1) * (P*n^2 - a*n) := by
    exact le_trans (by linarith : (a:ℝ) ≤ n-1) (le_mul_of_one_le_right
      (by linarith) (by linarith))
  change (a:ℝ)/n/P ≤ (n:ℝ)*(n-1)/(n*(n-1)+1)
  have z : 0 < (n:ℝ)*(n-1)+1 := by nlinarith
  rw [div_div,div_le_div_iff₀ (by positivity) z]
  linarith only [l]
end FormalResearch.Discrete.Paths.Fan
