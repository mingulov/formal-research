import FormalResearch.Discrete.FanCutoffMargins

/-!
# Below twelve letters: the two nontrivial cut alternatives suffice
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u : ℕ}

/-! ### Two integer cut bounds with monotone relaxations -/
section Cut

theorem cut_A (h : CutGrid n e l s k t) : e+t*l ≤ n*l+t*k := by
  have f := Nat.mul_le_mul_right l h.right
  have g := h.cols
  rw [Nat.sub_mul] at g
  omega

theorem cut_B (h : CutGrid n e l s k t) :
    e+k*n+t*n ≤ n*n+k*s+k*t := by
  have g := h.rows
  have v := Nat.mul_le_mul_right (n-t) h.left
  rw [Nat.sub_mul] at g
  have u : e+k*(n-t) ≤ k*s+n*(n-t) := by omega
  have r := Nat.mul_le_mul_left k h.right
  have p := Nat.mul_le_mul_left n h.right
  rw [Nat.mul_sub,Nat.mul_sub,mul_comm n t] at u
  rw [mul_comm n t] at p
  omega

theorem cut_B_relax (h : CutGrid n e l s k t) (q : n*s < e)
    (x : r ≤ k) (y : u ≤ t) :
    e+r*n+u*n ≤ n*n+r*s+r*u := by
  have v : s+t ≤ n := by
    by_contra! m
    have z : n-t ≤ s := by omega
    have c := h.rows.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (n-k) z) _)
    rw [← add_mul,Nat.add_sub_of_le h.left] at c
    exact q.not_ge c
  have i : k*(s+t)+r*n ≤ r*(s+t)+k*n := by
    have b := Nat.mul_le_mul_right (k-r) v
    rw [Nat.mul_sub,Nat.mul_sub] at b
    have z := Nat.mul_le_mul_left (s+t) x
    have p := Nat.mul_le_mul_left n x
    have j : (s+t)*k+n*r ≤ (s+t)*r+n*k := by omega
    simpa only [mul_comm] using j
  have j : r*t+u*n ≤ r*u+t*n := by
    have b := Nat.mul_le_mul_right (t-u) (x.trans h.left)
    rw [Nat.mul_sub,Nat.mul_sub] at b
    have z := Nat.mul_le_mul_left r y
    have p := Nat.mul_le_mul_left n y
    rw [mul_comm u n,mul_comm t n]
    omega
  rw [mul_add,mul_add] at i
  have b := cut_B h
  omega

end Cut

/-! ### Below twelve letters: the two nontrivial cut alternatives suffice -/
section Small

/-- Only the two minimal cuts and their nearest neighbors are tested.
This is a bounded check of pairs (n,e), never an enumeration of tables. -/
def cutScreen (n e : ℕ) : Bool :=
  let l := (e-1)/n
  let s := cutFloor n e 2
  let B := fun r u => n*n+r*s+r*u < e+r*n+u*n
  decide (2*e ≤ n*n ∨
    (n*s < e ∧
      (B (l+1) 1 ∨ (B (l+2) 1 ∧ B (l+1) 2 ∧ n*l+1 < e))))

def cutLine (n : ℕ) := (List.range (n*n+1)).all (cutScreen n)

theorem cut_screen (g : n < 12) (j : e ≤ n*n) : cutScreen n e = true := by
  have t : cutLine n = true := by
    have q : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact List.all_eq_true.mp t e (List.mem_range.mpr (Nat.lt_succ_of_le j))

theorem cut_small (g : n < 12) (j : e ≤ n*n) (z : n*n < 2*e)
    (h : CutGrid n e ((e-1)/n) (cutFloor n e 2) k t) : False := by
  have f := cut_screen g j
  simp only [cutScreen,decide_eq_true_eq] at f
  obtain ⟨v,d⟩ := f.resolve_left z.not_ge
  obtain ⟨i,m,u⟩ := d.resolve_left (cut_B_relax h v h.many h.high).not_gt
  have r := h.many
  have w := h.high
  have b := cut_A h
  have a : k = (e-1)/n+1 := by
    have c : ¬ (e-1)/n+2 ≤ k := fun q => i.not_ge (cut_B_relax h v q w)
    omega
  have q : t = 1 := by
    have c : ¬ 2 ≤ t := fun q => m.not_ge (cut_B_relax h v r q)
    omega
  rw [a,q,one_mul,one_mul] at b
  omega

end Small

end FormalResearch.Discrete.Paths.Fan
