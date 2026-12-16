import FormalResearch.Discrete.FanCuspExcess

/-!
# A heavy deficient row cannot pay for that slack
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

theorem cusp_high (r : CuspBarrier R v q B w u τ δ T)
    (y : V) (h : 1/2 ≤ brushCol R v y) :
    brushCol R v y ≤ tollSlice R v B y + δ + if T y then 1 else 0 := by
  by_cases e : T y
  · have z : 0 ≤ tollSlice R v B y := (game_slice_bound _ _ _ _).1
    rw [if_pos e]
    exact (Law.mass_one _ _).trans (le_add_of_nonneg_left (add_nonneg z (cusp_error r).1.le))
  rw [if_neg e,add_zero]
  exact r.high y e h

theorem cusp_light (r : CuspBarrier R v q B w u τ δ T) :
    ∀ x ∈ B, v.p x ≤ 1/2 := by
  intro x h
  by_contra! b
  obtain ⟨p,e,_⟩ := cusp_error r
  have m := (cusp_slack r).2
  let D := v.p x-(1-tollMass v B)
  have dp : 0 < D := by unfold D;linarith only [p,b,m]
  have g : q.av (brushCol R v) ≤ q.av (fun y => 1-tollMass v B +
      D*brushMark R x y + tollSlice R v (B.erase x) y + δ + if T y then 1 else 0) := by
    apply q.av_le
    intro y
    have z := toll_erase R v h y
    by_cases a : R (sides x y)
    · rw [brushMark,if_pos a,mul_one] at z ⊢
      have j : 1/2 ≤ brushCol R v y := by
        apply le_trans b.le
        rw [← Law.mass_single]
        exact v.mass_le (fun i q => (show i=x from q).symm ▸ a)
      unfold D
      linarith only [cusp_high r y j,z]
    have t := toll_base R v B y
    rw [z] at t
    rw [brushMark,if_neg a,mul_zero] at t ⊢
    split_ifs <;> linarith only [p,t]
  rw [r.col,Law.av_add,Law.av_add,Law.av_add,Law.av_add,Law.av_const,Law.av_scale,
    Law.av_const] at g
  have i := game_slice_mean (B:=fun j => j ∈ B.erase x)
    (fun i j => (r.bad i (mem_erase.mp j).2).le) v
  change q.av (tollSlice R v (B.erase x)) ≤ u*tollMass v (B.erase x) at i
  have o : tollMass v (B.erase x) + v.p x = tollMass v B := by
    rw [toll_mass,toll_mass,sum_erase_add _ _ h]
  have a := mul_lt_mul_of_pos_left (r.bad x h) dp
  change D*q.av (brushMark R x) < D*u at a
  have k := mul_le_mul_of_nonneg_right r.cap (by linarith only [p,m] : 0 ≤ 2*tollMass v B-1)
  unfold D at g a
  unfold Law.mass at e
  linarith only [g,i,a,k,e,m,congrArg (fun t => u*t) o]

end FormalResearch.Discrete.Paths.Fan
