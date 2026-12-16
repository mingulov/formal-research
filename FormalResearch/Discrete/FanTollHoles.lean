import FormalResearch.Discrete.FanTollCap

/-!
# The exact eleven even orders where the obstruction disappears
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

variable {r x y t : ℕ}

/-- The last eleven even orders of the first rounding band are
all safe. The column bound controls the lower side of 2x+t;
adding the two cuts controls the upper side. -/
theorem toll_holes (p : 32 ≤ r) (e : 8*r^2 < 2*m+14*r+22)
    (f : y+15 ≤ 8*r) (g : x ≤ m) (c : 2*m ≤ (x+1)*t)
    (d : 2*m*x+m*t ≤ (m+x)*y+x*t) : False := by
  have h := Nat.mul_le_mul_left (m+x) f
  have l : 1 ≤ m := by linarith only [p,Nat.mul_le_mul_left r p,e]
  have j : x ≤ y := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*m by omega)
    linarith only [d,Nat.mul_le_mul_right t g,Nat.mul_le_mul_right y g]
  have w : 2*x+1 ≤ m := by linarith only [j,p,Nat.mul_le_mul_left r p,e,f]
  have b : 2*x+t+9 ≤ 8*r := by
    by_contra! z
    have i := cut_factor _ _ _ _ w (show 8*r ≤ 2*x+t+8 by omega)
    have v : 0 ≤ ((8:ℤ)*x-24*r+33)^2 := sq_nonneg _
    zify at i d h c e p
    linarith only [v,i,d,h,c,e,p]
  have a : 8*r ≤ 2*x+t+9 := by
    by_contra! z
    have i := Nat.mul_le_mul_left (x+1) (show 2*x+t+10 ≤ 8*r by omega)
    have v : 0 ≤ ((x:ℤ)+3-2*r)^2 := sq_nonneg _
    zify at i c e p
    linarith only [v,i,c,e,p]
  have z : 2*x+t+9=8*r := le_antisymm b a
  rcases le_or_gt x (2*r) with v|v
  · have i := cut_factor _ _ _ _ v (show 2*x+24 ≤ 12*r by omega)
    linarith only [i,h,d,e,p,congrArg (fun v => m*v) z,congrArg (fun v => x*v) z]
  have i := cut_factor _ _ _ _ (show 2*r+1 ≤ x by omega) (show 4*r ≤ 2*x+13 by omega)
  linarith only [i,c,e,z,congrArg (fun v => x*v) z]

theorem toll_eleven (v : 5 ≤ a) (g : cutScan (2*m) (2*m*m) a = true)
    (p : 1 ≤ m) (l : 2*m+14*2^a ≤ 8*(2^a)^2) :
    2*m+14*2^a+22 ≤ 8*(2^a)^2 := by
  have ne : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by have : 0 < m := p; positivity)
  obtain ⟨k,t,h⟩ := (cut_scan ne).mp g
  obtain ⟨x,_,_,j,c,d,_⟩ := toll_eliminate p h
  have f := (toll_floor p (show 1 ≤ a by omega)).mp le_rfl
  have r : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) v
  have u : cutFloor (2*m) (2*m*m) a+15 ≤ 8*2^a := by
    by_contra! z
    have q := Nat.mul_le_mul_right (2^a) (show 8*2^a ≤ cutFloor (2*m) (2*m*m) a+14 by omega)
    linarith only [f,l,q]
  exact le_of_not_gt (fun e => toll_holes r e u j c d)

end FormalResearch.Discrete.Paths.Fan
