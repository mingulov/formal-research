import FormalResearch.Discrete.FanCuspSampler

/-!
# A common explicit scale for lower and upper bounds
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

def cuspLevel (a b m : ℕ) := gaugeIndex (max 1 ((b:ℝ)/(2*(m:ℝ)^2*a)))

theorem cusp_level (p : 3 ≤ m) (v : 2 ≤ a) (w : a ≤ b)
    (c : L = cuspLevel a b m) :
    1 ≤ L ∧ L ≤ b ∧ 2*(m:ℝ)^2*L*a*log L ≤ b ∧
      (b:ℝ) ≤ 4*(m:ℝ)^2*L*a*(1+log L) := by
  let K := 2*(m:ℝ)^2*a
  have mp : (3:ℝ) ≤ m := by exact_mod_cast p
  have ap : (2:ℝ) ≤ a := by exact_mod_cast v
  have bp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have j : 1 ≤ K := by
    unfold K
    have l : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ (by linarith only [mp])
    linarith only [ap,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) a)]
  have k := zero_lt_one.trans_le j
  let z := max 1 ((b:ℝ)/K)
  have o : 1 ≤ z := le_max_left _ _
  have g : (b:ℝ) ≤ z*K := (div_le_iff₀ k).mp (le_max_right _ _)
  change L = gaugeIndex z at c
  obtain ⟨f,l,t⟩ := gauge_index o
  rw [← c] at f l t
  have lp := zero_lt_one.trans_le f
  have h : L*(1+log z)=z := by
    rw [c,gaugeIndex]
    exact div_mul_cancel₀ _ (by have := log_nonneg o;positivity)
  refine ⟨f,l.trans (max_le bp (div_le_self (by positivity) j)),?_,?_⟩
  · by_cases r : (b:ℝ)/K ≤ 1
    · have i : z=1 := max_eq_left r
      have y : L=1 := le_antisymm (l.trans_eq i) f
      rw [y,log_one,mul_zero]
      positivity
    have i : z=(b:ℝ)/K := max_eq_right (le_of_not_ge r)
    have y : z*K=b := by rw [i,div_mul_cancel₀ _ k.ne']
    have u := mul_le_mul_of_nonneg_right (log_le_log (zero_lt_one.trans_le f) l)
      (by positivity : 0 ≤ L*K)
    have a' := congrArg (fun x => x*K) h
    have b' : 0 ≤ L*K := by positivity
    unfold K at u a' b' y
    linarith only [y,u,a',b']
  have y := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ L*K)
  have b' := congrArg (fun x => x*K) h
  unfold K at g y b'
  linarith only [g,y,b']

theorem cusp_quadratic (b : ℕ) : (b:ℝ)^2*(1/2)^b ≤ 3 := by
  induction b with
  | zero => norm_num
  | succ b i =>
    rw [Nat.cast_succ,pow_succ (1/2:ℝ) b]
    linarith only [i,gauge_half b,
      pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=b)]

end FormalResearch.Discrete.Paths.Fan
