import FormalResearch.Discrete.FanTollLate

/-!
# Exactly eleven skipped orders for every repeated width at least five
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

/-- Within the range starting at the least obstructed side, the
following even orders (and only these) revert to bounded factors. -/
def tollSkipped (a n : ℕ) :=
  (a=3 ∧ n=408) ∨ (a=4 ∧ (n=1838 ∨ n=1840)) ∨
    (5 ≤ a ∧ n+14*2^a ≤ 8*(2^a)^2 ∧ 8*(2^a)^2 < n+14*2^a+22)

theorem toll_exceptional (v : 1 ≤ a) (l : a ≤ 4) (p : 1 ≤ m)
    (u : tollSide a ≤ 2*m) (w : 2*m ≤ tollStart a*2^a) :
    cutScan (2*m) (2*m*m) a = true ↔ ¬ tollSkipped a (2*m) := by
  have z : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  have b : m+1 ≤ 4*2^a*(2^a-1) := by
    rcases z with rfl|rfl|rfl|rfl <;> norm_num [tollStart] at w ⊢ <;> omega
  rw [show (cutScan (2*m) (2*m*m) a = true) ↔ tollTry m a = true from
    ⟨toll_limit p v b,toll_try_reverse⟩]
  unfold tollSkipped
  rcases z with rfl|rfl|rfl|rfl <;> norm_num [tollSide,tollStart] at u w
  · have j : m=6 ∨ m=7 := by omega
    rcases j with rfl|rfl <;> decide
  · have j : m=39 ∨ m=40 ∨ m=41 ∨ m=42 := by omega
    rcases j with rfl|rfl|rfl|rfl <;> decide
  · have j : m=201 ∨ m=202 ∨ m=203 ∨ m=204 ∨ m=205 ∨ m=206 ∨ m=207 ∨ m=208 := by omega
    rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have j : m=913 ∨ m=914 ∨ m=915 ∨ m=916 ∨ m=917 ∨ m=918 ∨ m=919 ∨ m=920 := by omega
    rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem toll_skipped_start (g : tollSkipped a n) :
    n ≤ tollStart a*2^a := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨l,h,_⟩
  · decide
  · rcases h with rfl|rfl <;> decide
  have p : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) l
  have q : tollStart a+14=8*2^a := by rw [toll_start l];omega
  linarith only [h,congrArg (fun w => w*2^a) q]

theorem toll_windows (p : 1 ≤ m) (v : 1 ≤ a) :
    cutScan (2*m) (2*m*m) a = true ↔ tollSide a ≤ 2*m ∧ ¬ tollSkipped a (2*m) := by
  by_cases u : tollSide a ≤ 2*m
  swap
  · exact ⟨fun g => (u (toll_minimal p v g)).elim,fun h => (u h.1).elim⟩
  rw [and_iff_right u]
  rcases lt_or_ge (tollStart a*2^a) (2*m) with b|b
  · exact ⟨fun _ g => b.not_ge (toll_skipped_start g),fun _ => toll_late v b⟩
  rcases lt_or_ge a 5 with l|l
  · exact toll_exceptional v (by omega) p u b
  have k : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) l
  have q : tollStart a+14=8*2^a := by rw [toll_start l];omega
  have d : 2*m+14*2^a ≤ 8*(2^a)^2 := by
    linarith only [b,congrArg (fun w => w*2^a) q]
  constructor
  · intro g e
    rcases e with ⟨e,_⟩|⟨e,_⟩|⟨_,_,e⟩
    · omega
    · omega
    exact e.not_ge (toll_eleven l g p d)
  intro h
  rw [toll_large l] at u
  exact toll_band l (by omega) (le_of_not_gt (fun w => h (.inr (.inr ⟨l,d,w⟩))))

end FormalResearch.Discrete.Paths.Fan
