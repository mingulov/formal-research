import FormalResearch.Discrete.FanTollSmall

/-!
# Four small exceptional half-area thresholds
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

theorem toll_large (l : 5 ≤ a) : tollSide a = 8*(2^a)^2+2-15*2^a := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' l
  rfl

theorem toll_short_check (p : 1 ≤ m) (v : 1 ≤ a) (l : a ≤ 4)
    (u : 8*(2^a)^2+2 ≤ 2*m+15*2^a) (w : 2*m < tollSide a) :
    m+1 ≤ 4*2^a*(2^a-1) ∧ tollTry m a = false := by
  have z : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases z with rfl|rfl|rfl|rfl <;> norm_num [tollSide] at u w ⊢
  · have e : m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide
  · have e : m=35 ∨ m=36 ∨ m=37 ∨ m=38 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide
  · have e : m=197 ∨ m=198 ∨ m=199 ∨ m=200 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide
  · have e : m=905 ∨ m=906 ∨ m=907 ∨ m=908 ∨ m=909 ∨ m=910 ∨ m=911 ∨ m=912 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem toll_minimal (p : 1 ≤ m) (v : 1 ≤ a)
    (g : cutScan (2*m) (2*m*m) a = true) : tollSide a ≤ 2*m := by
  have u := toll_order p v g
  rcases le_or_gt 5 a with l|l
  · rw [toll_large l]
    omega
  by_contra! w
  obtain ⟨e,h⟩ := toll_short_check p v (by omega) u w
  exact Bool.noConfusion (h.symm.trans (toll_limit p v e g))


theorem toll_try_reverse
    (h : tollTry m a = true) : cutScan (2*m) (2*m*m) a = true := by
  rw [tollTry,List.any_eq_true] at h
  obtain ⟨x,i,h⟩ := h
  have q := (lt_min_iff.mp (List.mem_range.mp i)).2
  rw [cutScan,List.any_eq_true]
  exact ⟨m+x,List.mem_range.mpr (by omega),h⟩

end FormalResearch.Discrete.Paths.Fan
