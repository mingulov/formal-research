import FormalResearch.Discrete.FanFiniteTilt

/-!
# The scale of the rare tag and the floor loss
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t ε : ℝ}

theorem finite_factor (hd : 1 ≤ d) (c : 0 ≤ C)
    (hp : 0 < P) (n : 0 < δ) (e : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/2 ∧ 2*u ≤ δ*P ∧ 2*C*(u*(1+2*d))^d < P*ε := by
  let z := min 1 (P*ε/(2*C+1))
  let u := min (1/2) (min (δ*P/2) (z/(1+2*d)))
  have w : 0 < z := lt_min zero_lt_one (by positivity)
  have y : 0 < u := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have a : u ≤ δ*P/2 := (min_le_right _ _).trans (min_le_left _ _)
  have b : u*(1+2*d) ≤ z := (le_div_iff₀ (by positivity : (0:ℝ) < 1+2*d)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have s : z*(2*C+1) ≤ P*ε := (le_div_iff₀ (by positivity : 0 < 2*C+1)).mp (min_le_right _ _)
  refine ⟨u,y,min_le_left _ _,by linarith only [a],?_⟩
  have f := pow_le_pow_of_le_one (by positivity : 0 ≤ u*(1+2*d))
    (b.trans (min_le_left _ _)) hd
  rw [pow_one] at f
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (f.trans b) (by positivity))
    (by linarith only [w,s])

def finiteSize (t : ℝ) (a : ℕ) := ⌊t^a⌋₊

theorem finite_size (ht : 1 < t) (a : ℕ) :
    1 ≤ finiteSize t a ∧ t^a ≤ 2*(finiteSize t a:ℝ) ∧ (finiteSize t a:ℝ) ≤ t^a := by
  have k := one_le_pow₀ (n:=a) ht.le
  have v : 1 ≤ finiteSize t a := Nat.floor_pos.mpr k
  have x : (1:ℝ) ≤ finiteSize t a := by exact_mod_cast v
  refine ⟨v,?_,Nat.floor_le (zero_le_one.trans k)⟩
  unfold finiteSize at x ⊢
  linarith only [x,Nat.lt_floor_add_one (t^a)]

theorem finite_occupancy_floor (ht : 1 < t) (g : 0 ≤ γ) (f : 1 ≤ t*γ) (a : ℕ) :
    1 ≤ 2*(finiteSize t a:ℝ)*γ^a := by
  have y := one_le_pow₀ (n:=a) f
  rw [mul_pow] at y
  exact y.trans (mul_le_mul_of_nonneg_right (finite_size ht a).2.1 (pow_nonneg g a))

theorem finite_gap (ht : 1 < t) (n : 0 < α) (g : α < γ) (d : ℕ) :
    ∃ N : ℕ, ∀ a ≥ N, (a:ℝ)/finiteSize t a ≤ (γ-α)*α^(d-1) := by
  have p : 0 < t := zero_lt_one.trans ht
  have y := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (inv_nonneg.mpr p.le) ((inv_lt_one₀ p).mpr ht)).const_mul (2:ℝ)
  rw [mul_zero] at y
  obtain ⟨N,l⟩ := eventually_atTop.1
    (y.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr g) (pow_pos n (d-1)))))
  refine ⟨N,?_⟩
  intro a z
  have v : 2*((a:ℝ)^1*t⁻¹^a) < (γ-α)*α^(d-1) := l a z
  rw [pow_one,inv_pow,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (pow_pos p _)] at v
  obtain ⟨k,b,_⟩ := finite_size ht a
  rw [div_le_iff₀ (show 0 < (finiteSize t a:ℝ) by exact_mod_cast k)]
  linarith only [v,mul_le_mul_of_nonneg_left b (mul_pos (sub_pos.mpr g) (pow_pos n (d-1))).le]

end FormalResearch.Discrete.Paths.Fan
