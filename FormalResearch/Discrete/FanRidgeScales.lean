import FormalResearch.Discrete.FanRidgeSampler

/-!
# A hub cutoff of order log b over b
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem ridge_scale (l : 1 ≤ b) (e : L=gaugeIndex b) (n : 0 < α) (j : α ≤ 1) :
    ∃ τ : ℝ, 1 ≤ L ∧ 0 < τ ∧ τ ≤ 1/32 ∧ 1 ≤ 1/α ∧
      1 ≤ 32/α ∧ 1/2 ≤ 1/α*α ∧ (1/2)^b ≤ 32/α*(α*τ) ∧
      1/2 ≤ 32/α*L*(α*τ) ∧ 4*b*τ ≤ 1+log L := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast l
  obtain ⟨x,y,z⟩ := gauge_index h
  rw [← e] at x y z
  have p := zero_lt_one.trans_le x
  have t : 0 < 1+log (b:ℝ) := by have := log_nonneg h;positivity
  have i : L*(1+log (b:ℝ))=b := by rw [e,gaugeIndex,div_mul_cancel₀ _ t.ne']
  refine ⟨1/(32*L),x,by positivity,one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) x),(one_le_div n).mpr j,
    (one_le_div n).mpr (by linarith only [j]),?_,?_,?_,?_⟩
  · rw [div_mul_cancel₀ _ n.ne']
    norm_num
  · have q := mul_le_mul_of_nonneg_right y (by positivity : (0:ℝ) ≤ (1/2)^b)
    field_simp
    linarith only [q,gauge_half b]
  · field_simp
    norm_num
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left z p.le,i,Nat.cast_nonneg (α:=ℝ) b]

def ridgeAlpha (M : ℕ) (u ε : ℝ) := ε*u/(128*M)

theorem ridge_alpha (m : 1 ≤ M) (p : 0 < u) (h : u ≤ 1/4)
    (n : 0 < ε) (l : ε ≤ u) (t : α=ridgeAlpha M u ε) :
    0 < α ∧ α ≤ 1 ∧ 128*(M*α) = ε*u := by
  have j : (1:ℝ) ≤ M := by exact_mod_cast m
  have k := zero_lt_one.trans_le j
  rw [t,ridgeAlpha]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_,by field_simp⟩
  linarith only [mul_le_mul_of_nonneg_left h n.le,l,h,j]

end FormalResearch.Discrete.Paths.Fan
