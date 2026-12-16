import FormalResearch.Discrete.FanRimExact

/-!
# Putting both sides of the jump on the same scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

variable {m : ℕ}

theorem rim_compare (p : 3 ≤ m) (v : 2 ≤ a) (o : m+1=2^a)
    (q : 1 ≤ d) (e : L=cuspLevel a b m) :
    gaugeFactor a b d ≤ 2*(m:ℝ)^2*a*L := by
  let K := 2*(m:ℝ)^2*a
  let x := max 1 ((b:ℝ)/K)
  let y := gaugeLoad a b
  have j : (3:ℝ) ≤ m := by exact_mod_cast p
  have i : (2:ℝ) ≤ a := by exact_mod_cast v
  have s : (m:ℝ)+1 ≤ K := by
    unfold K
    nlinarith only [j,mul_le_mul_of_nonneg_left i (sq_nonneg (m:ℝ))]
  have k : 1 ≤ K := by linarith only [s,j]
  have kp := zero_lt_one.trans_le k
  have t : (1/2:ℝ)^a*(m+1) = 1 := cusp_power _ o
  have c : x ≤ y := by
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    rw [div_le_iff₀ kp]
    have h : 1 ≤ (1/2:ℝ)^a*K :=
      t.ge.trans (mul_le_mul_of_nonneg_left s (by positivity))
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) b)]
  have xp : 1 ≤ x := le_max_left _ _
  have j' : y ≤ K*x := by
    have g : (b:ℝ) ≤ x*K := (div_le_iff₀ kp).mp (le_max_right _ _)
    refine max_le (one_le_mul_of_one_le_of_one_le k xp) ?_
    rw [mul_comm K]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans g
  have n := xp.trans c
  obtain ⟨z,l,f,g,_⟩ := gauge_split q (gauge_index n).1
  have h := zero_lt_one.trans_le l
  have m : 0 < 1+log x := by have := log_nonneg xp;positivity
  change L=gaugeIndex x at e
  calc
    gaugeFactor a b d = z^d := f
    _ ≤ z^d*z := le_mul_of_one_le_right (by positivity) l
    _ = gaugeIndex y := g
    _ ≤ y/(1+log x) := div_le_div_of_nonneg_left
      (zero_le_one.trans n) m (add_le_add_right (log_le_log (zero_lt_one.trans_le xp) c) _)
    _ ≤ K*x/(1+log x) := div_le_div_of_nonneg_right j' m.le
    _ = _ := by rw [e,gaugeIndex,mul_div_assoc]

end FormalResearch.Discrete.Paths.Fan
