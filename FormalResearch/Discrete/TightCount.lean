import FormalResearch.Discrete.TightSweep

/-!
# Closing the trace and counting labelled assignments

Distinguish a hub z and its successor x. The remaining m blocks are
unconstrained as variables, but every link, including the last one
back to z, is tested. In particular m = 0 still tests both directions.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] {r : ℕ} {w : E → Fin r → V}

def follows (adj : E → E → Prop) (goal : E → Prop) : (m : ℕ) → E → (Fin m → E) → Prop
  | 0, x, _ => goal x
  | m+1, x, u => adj x (u 0) ∧ follows adj goal m (u 0) (fun j => u j.succ)

def ringOK (adj : E → E → Prop) (m : ℕ) (u : Fin (m+2) → E) : Prop :=
  adj (u 0) (u (Fin.succ 0)) ∧ follows adj (fun y => adj y (u 0)) m
    (u (Fin.succ 0)) (fun j => u j.succ.succ)

def closing (w : E → Fin r → V) (a : E × E) : ℝ :=
  if Link w a.2 a.1 then 1 else 0

def weight (w : E → Fin r → V) (m : ℕ) (a : E × E) : ℝ :=
  if Link w a.1 a.2 then transfer (key w) (rounds (List.finRange r) m) (closing w) a else 0

theorem sum_cons (m : ℕ) (f : (Fin (m+1) → E) → ℝ) :
    ∑ u, f u = ∑ z : E, ∑ v : Fin m → E, f (Fin.cons z v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => E)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem paths (hw : Function.Injective w) (goal : E → Prop) (m : ℕ) (x : E) :
    transfer (apart w) (rounds (List.finRange r) m)
      (fun y => if goal y then (1:ℝ) else 0) x =
      ∑ u : Fin m → E, if follows (Link w) goal m x u then 1 else 0 := by
  induction m generalizing x with
  | zero => by_cases h : goal x <;> simp [rounds,transfer,follows,h]
  | succ m ih =>
    rw [rounds,transfer_append,sweep hw,sum_cons m]
    apply sum_congr rfl
    intro z _
    by_cases h : Link w x z
    · simp [follows,h,ih]
    simp [follows,h]

theorem count (hw : Function.Injective w) (m : ℕ) :
    (∑ a, weight w m a) =
      (Fintype.card {u : Fin (m+2) → E // ringOK (Link w) m u} : ℝ) := by
  rw [Fintype.card_subtype,← sum_boole,Fintype.sum_prod_type,sum_cons (m+1)]
  apply sum_congr rfl
  intro z _
  rw [sum_cons m]
  apply sum_congr rfl
  intro x _
  by_cases h : Link w z x
  · simp only [weight,h,↓reduceIte,transfer_tied,ringOK,Fin.cons_zero,Fin.cons_succ,true_and]
    exact paths hw (fun y => Link w y z) m x
  simp [weight,ringOK,h]

end FormalResearch.Discrete.Tight
