import FormalResearch.Discrete.FanTollFill

/-!
# The least side length under uniform sampling at one half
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

theorem toll_first (v : 1 ≤ a) :
    ∃ m : ℕ, 1 ≤ m ∧ tollSide a = 2*m ∧ cutScan (2*m) (2*m*m) a = true := by
  rcases lt_or_ge a 5 with p|p
  · have z : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases z with rfl|rfl|rfl|rfl
    · exact ⟨6,by decide,rfl,toll_try_reverse (by decide)⟩
    · exact ⟨39,by decide,rfl,toll_try_reverse (by decide)⟩
    · exact ⟨201,by decide,rfl,toll_try_reverse (by decide)⟩
    · exact ⟨913,by decide,rfl,toll_try_reverse (by decide)⟩
  let r := 2^a
  have b : 32 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) p
  have z : r=2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel v]
  have h := Nat.mul_le_mul_left r b
  change r*32 ≤ r*r at h
  rw [← pow_two] at h
  let m := (8*r^2+2-15*r)/2
  have j : 2*m+15*r=8*r^2+2 := by unfold m;omega
  refine ⟨m,by omega,?_,toll_fit_large p rfl j⟩
  rw [toll_large p]
  change 8*r^2+2-15*r = _
  omega

theorem toll_even [Nonempty V] (e : Paths.density (gamePrior V) R = 1/2) :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card V = 2*m ∧ cutArea R = 2*m*m := by
  have p := Fintype.card_pos (α:=V)
  rw [cut_density,div_eq_div_iff (by positivity) (by norm_num),one_mul] at e
  have z : cutArea R*2=(Fintype.card V)^2 := by exact_mod_cast e
  let m := Fintype.card V/2
  have v : Fintype.card V=2*m := by
    have a : Fintype.card V=2*m ∨ Fintype.card V=2*m+1 := by unfold m;omega
    refine a.resolve_right ?_
    intro f
    rw [f,show (2*m+1)^2 = 2*(2*m*m+2*m)+1 by ring] at z
    omega
  refine ⟨m,by omega,v,?_⟩
  rw [v] at z
  linarith only [z]

end FormalResearch.Discrete.Paths.Fan
