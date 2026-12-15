import FormalResearch.Discrete.FanTailCases

/-!
# An explicit loss in the lower-density case

The row lattice now excludes one additional column. This
costs a relative amount at least 1/n³ in the low ratio.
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



def secondQ (n : ℝ) := n*(n-2)/(n*(n-2)+1)

theorem second_low [Nonempty V] (hp : 0 < P) (pl : P ≤ (Fintype.card V-1:ℝ)/Fintype.card V)
    (e : Paths.density (uniformPair V) R = P) (i : V)
    (u : rowMass (uniformPair V) R i < P) :
    rowMass (uniformPair V) R i/P ≤ secondQ (Fintype.card V) := by
  let n := Fintype.card V
  have t : 0 < (n:ℝ) := by unfold n; positivity
  let a := Fintype.card { y // hit R y i }
  have x : rowMass (uniformPair V) R i = (a:ℝ)/n := mass_uniform _
  rw [x] at u ⊢
  have f : (a:ℝ) < (n:ℝ)-1 := (div_lt_div_iff_of_pos_right t).mp (u.trans_le pl)
  have f' : a+1 < n := by exact_mod_cast (show (a:ℝ)+1 < n by linarith)
  have g : (a:ℝ)+2 ≤ n := by exact_mod_cast (show a+2 ≤ n by omega)
  have k : ((occupied R).card:ℝ) = P*n^2 := (uniform_count R).trans (by rw [e])
  have y : a*n < (occupied R).card := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [k,Nat.cast_mul,sq,← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ t).mp u) t
  have w : (a:ℝ)*n+1 ≤ P*n^2 := by rw [← k]; exact_mod_cast y
  have l : (a:ℝ) ≤ ((n:ℝ)-2) * (P*n^2 - a*n) := by
    exact le_trans (by linarith : (a:ℝ) ≤ n-2) (le_mul_of_one_le_right
      (by linarith) (by linarith))
  change (a:ℝ)/n/P ≤ (n:ℝ)*(n-2)/(n*(n-2)+1)
  have z : 0 < (n:ℝ)*(n-2)+1 := by nlinarith
  rw [div_div,div_le_div_iff₀ (by positivity) z]
  linarith only [l]

theorem second_factor (v : 2 ≤ x) :
    0 ≤ secondQ x ∧ secondQ x * (1+1/x^3) ≤ widthQ x := by
  have t : 0 < x := by linarith
  have u := sub_nonneg.mpr v
  have n : 0 < x*(x-2)+1 := by positivity
  have f : 0 < x-1 := by linarith
  have w : 0 < x*(x-1)+1 := by positivity
  refine ⟨div_nonneg (by positivity) n.le,?_⟩
  unfold secondQ widthQ
  field_simp
  linarith only [sq_nonneg (x-1),v]
end FormalResearch.Discrete.Paths.Fan
