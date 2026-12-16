import FormalResearch.Discrete.FanCuspPrice

/-!
# The counting constraint forces a unique nondeficient row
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

theorem cusp_saturation (r : CuspBarrier R v q B w u τ δ T)
    (e : u*(m+1)=1) : m+1 ≤ B.card := by
  obtain ⟨p,o,_⟩ := cusp_error r
  have h := (cusp_slack r).2
  have g : q.av (brushCol R v) ≤ q.av (fun y =>
      1-tollMass v B + (tollMass v B-1/2)*tollCount R B y +
        (δ + if T y then 1 else 0)) := by
    apply q.av_le
    intro y
    refine cusp_plane r (by split_ifs <;> positivity) y (fun j => ?_)
    rw [← add_assoc]
    exact cusp_high r y j
  rw [r.col,Law.av_add,Law.av_add,Law.av_const,Law.av_scale,Law.av_add,Law.av_const] at g
  unfold Law.mass at o
  by_contra! small
  have b : (B.card:ℝ) ≤ m := by exact_mod_cast (show B.card ≤ m by omega)
  have j : q.av (tollCount R B) ≤ 1-u := by
    linarith only [e,cusp_count r,mul_le_mul_of_nonneg_right b r.pos.le]
  have f := mul_le_mul_of_nonneg_left j (by linarith only [p,h] : 0 ≤ tollMass v B-1/2)
  linarith only [g,o,f,(cusp_slack r).1]

theorem cusp_unique (r : CuspBarrier R v q B w u τ δ T)
    (e : u*(m+1)=1) (n : Fintype.card V ≤ m+2) :
    insert w B = univ ∧ B.card=m+1 ∧ q.av (tollCount R B) ≤ 1 := by
  have s := cusp_saturation r e
  have h : insert w B = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_insert_of_notMem r.good]
    omega
  have a := congrArg Finset.card h
  rw [card_insert_of_notMem r.good,card_univ] at a
  have b : B.card=m+1 := by omega
  refine ⟨h,b,(cusp_count r).trans ?_⟩
  rw [b,Nat.cast_add,Nat.cast_one,mul_comm,e]

end FormalResearch.Discrete.Paths.Fan
