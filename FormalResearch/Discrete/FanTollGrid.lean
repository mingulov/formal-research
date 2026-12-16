import FormalResearch.Discrete.FanTollRound

/-!
# Eliminate the number of high columns at exactly half area
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

variable {x r y t : ℕ}

theorem toll_area (p : 1 ≤ m) : (1/2:ℝ) = ((2*m*m:ℕ):ℝ)/((2*m:ℕ):ℝ)^2 := by
  have : 0 < m := p
  push_cast
  field_simp

theorem toll_floor (p : 1 ≤ m) (v : 1 ≤ a) :
    y ≤ cutFloor (2*m) (2*m*m) a ↔ y*2^a < 2*m := by
  have l : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by have : 0 < m := p; positivity)
  rw [cut_floor (by omega) l v (toll_area p),div_pow,one_pow,← mul_div_assoc,
    mul_one,lt_div_iff₀ (by positivity)]
  norm_cast

theorem toll_line (p : 1 ≤ m) : (2*m*m-1)/(2*m)+1=m := by
  have h : ∀ y, y ≤ (2*m*m-1)/(2*m) ↔ y*2 < 2*m := by
    intro y
    simpa only [cut_floor_one,pow_one] using toll_floor (y:=y) p le_rfl
  have j := (h (m-1)).mpr (by omega)
  have i := (h _).mp le_rfl
  omega

theorem toll_eliminate (p : 1 ≤ m) (h : CutGrid (2*m) (2*m*m)
    ((2*m*m-1)/(2*m)) y k t) :
    ∃ x : ℕ, k=m+x ∧ 1 ≤ x ∧ x ≤ m ∧ 2*m ≤ (x+1)*t ∧
      2*m*x+m*t ≤ (m+x)*y+x*t ∧
      2*m*(x^2+m) ≤ y*((x^2+m)+x*(m+1)) := by
  have b := h.wide
  have l := toll_line p
  have f : k = m+(k-m) := by omega
  let x := k-m
  have q : k=m+x := f
  have e : 1 ≤ x := by omega
  have u : x ≤ m := by have := h.left;omega
  have g := cut_A h
  have j := cut_B h
  rw [q] at g j
  have c : 2*m ≤ (x+1)*t := by
    linarith only [g,congrArg (fun w => w*t) l,congrArg (fun w => w*m) l]
  have d : 2*m*x+m*t ≤ (m+x)*y+x*t := by linarith only [j]
  refine ⟨x,q,e,u,c,d,?_⟩
  linarith only [Nat.mul_le_mul_left (x+1) d,cut_factor _ _ _ _ u c]

end FormalResearch.Discrete.Paths.Fan
