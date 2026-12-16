import FormalResearch.Discrete.FanCutoffLift

/-!
# One-dimensional integer decision procedure
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

/-- Minimal number of high columns for k restricted rows, assuming
n·l < e and l < k. Only the single row budget check remains. -/
def cutLeast (n e l k : ℕ) := (e-1-n*l)/(k-l)+1

def cutTry (n e l s k : ℕ) : Bool :=
  let t := cutLeast n e l k
  decide (l+1 ≤ k ∧ n ≤ k+l ∧ t ≤ n ∧ e ≤ k*s+(n-k)*(n-t))

def cutScan (n e a : ℕ) :=
  (List.range (n+1)).any (cutTry n e ((e-1)/n) (cutFloor n e a))

theorem cut_least (v : n*l < e) (g : l+1 ≤ k) (w : t ≤ n) :
    cutLeast n e l k ≤ t ↔ e ≤ t*k+(n-t)*l := by
  rw [cutLeast,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.mul_sub,Nat.sub_mul]
  have i := Nat.mul_le_mul_left t (show l ≤ k by omega)
  have j := Nat.mul_le_mul_right l w
  omega

theorem cut_try (v : n*l < e) (g : k ≤ n) :
    cutTry n e l s k = true ↔ ∃ t, CutGrid n e l s k t := by
  simp only [cutTry,decide_eq_true_eq]
  constructor
  · rintro ⟨p,q,a,b⟩
    exact ⟨_,g,a,p,Nat.succ_pos _,(cut_least v p a).mp le_rfl,b,q⟩
  rintro ⟨t,h⟩
  have j := (cut_least v h.many h.right).mpr h.cols
  exact ⟨h.many,h.wide,j.trans h.right,h.rows.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left j _)) _)⟩

theorem cut_scan (ne : 1 ≤ e) :
    cutScan n e a = true ↔ ∃ k t, CutGrid n e ((e-1)/n) (cutFloor n e a) k t := by
  have v : n*((e-1)/n) < e := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  rw [cutScan,List.any_eq_true]
  constructor
  · rintro ⟨k,p,u⟩
    exact ⟨k,(cut_try v (Nat.le_of_lt_succ (List.mem_range.mp p))).mp u⟩
  rintro ⟨k,t,h⟩
  exact ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le h.left),(cut_try v h.left).mpr ⟨t,h⟩⟩

end FormalResearch.Discrete.Paths.Fan
