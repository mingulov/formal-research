import FormalResearch.Discrete.FanCuspHeavy

/-!
# An affine price for every column with a bounded error
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

theorem cusp_plane (r : CuspBarrier R v q B w u τ δ T)
    (n : 0 ≤ ε) (y : V) (z : 1/2 ≤ brushCol R v y →
      brushCol R v y ≤ tollSlice R v B y + ε) :
    brushCol R v y ≤ 1-tollMass v B + (tollMass v B-1/2)*tollCount R B y + ε := by
  have p := (cusp_error r).1
  have m := (cusp_slack r).2
  rcases lt_trichotomy (tollLive R B y).card 1 with a|a|a
  · have i := card_eq_zero.mp (show (tollLive R B y).card=0 by omega)
    have f := toll_base R v B y
    rw [toll_slice,i,sum_empty] at f
    rw [tollCount,i,card_empty,Nat.cast_zero,mul_zero]
    linarith only [f,n]
  · rw [tollCount,a,Nat.cast_one,mul_one]
    rcases le_or_gt (brushCol R v y) (1/2) with f|f
    · linarith only [f,n]
    obtain ⟨x,b⟩ := card_eq_one.mp a
    have d : x ∈ B := (mem_filter.mp
      (show x ∈ tollLive R B y by rw [b];exact mem_singleton_self _)).1
    have j := z f.le
    rw [toll_slice,b,sum_singleton] at j
    linarith only [j,cusp_light r x d]
  have h : brushCol R v y ≤ tollMass v B + ε := by
    rcases le_or_gt (brushCol R v y) (1/2) with f|f
    · linarith only [f,m,n,p]
    exact (z f.le).trans (add_le_add_left (game_slice_bound _ _ _ _).2 _)
  have j : 2 ≤ tollCount R B y := by
    unfold tollCount
    exact_mod_cast (show 2 ≤ (tollLive R B y).card by omega)
  linarith only [h,mul_le_mul_of_nonneg_left j
    (by linarith only [m,p] : 0 ≤ tollMass v B-1/2)]

theorem cusp_count (r : CuspBarrier R v q B w u τ δ T) :
    q.av (tollCount R B) ≤ B.card*u := by
  rw [toll_counts]
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=B) (fun x h => (r.bad x h).le)

end FormalResearch.Discrete.Paths.Fan
