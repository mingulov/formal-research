import FormalResearch.Discrete.FanTollTail

/-!
# An unbroken infinite tail of obstructions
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

def tollStart (a : ℕ) :=
  match a with
  | 0 => 0
  | 1 => 7
  | 2 => 21
  | 3 => 52
  | 4 => 115
  | a => 8*2^a-14

theorem toll_start (l : 5 ≤ a) : tollStart a = 8*2^a-14 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' l
  rfl

theorem toll_slope (v : 1 ≤ a) :
    4*2^a ≤ tollStart a+3 ∧
      8*(2^a)^2+2^a ≤ tollStart a*(2^a+2)+8 ∧
      8*(2^a)^2 ≤ tollStart a*(2^a+2)+2^a+4 := by
  rcases lt_or_ge a 5 with l|l
  · have z : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases z with rfl|rfl|rfl|rfl <;> decide
  have p : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) l
  have q : tollStart a+14=8*2^a := by rw [toll_start l];omega
  have f := congrArg (fun w => w*2^a) q
  exact ⟨by omega,by linarith only [p,q,f],by linarith only [p,q,f]⟩

theorem toll_late (v : 1 ≤ a) (g : tollStart a*2^a < 2*m) :
    cutScan (2*m) (2*m*m) a = true := by
  have k : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0<2) v
  obtain ⟨f,h,d⟩ := toll_slope v
  have p : 1 ≤ m := by omega
  let y := cutFloor (2*m) (2*m*m) a
  have l : y*2^a < 2*m := (toll_floor p v).mp le_rfl
  have u : 2*m ≤ (y+1)*2^a := by
    by_contra! j
    exact (Nat.not_succ_le_self y) ((toll_floor p v).mpr j)
  have b : tollStart a ≤ y := (toll_floor p v).mpr g
  have q := Nat.mul_le_mul_right (2^a+2) b
  have t : 2*2^a+1 ≤ m := by
    linarith only [g,k,Nat.mul_le_mul_right (2^a) (show 5 ≤ tollStart a by omega)]
  exact toll_tail v p rfl t l u (by omega) (by omega) (by omega)

end FormalResearch.Discrete.Paths.Fan
