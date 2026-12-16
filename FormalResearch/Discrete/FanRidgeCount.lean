import FormalResearch.Discrete.FanRidgeCross

/-!
# Counting significant bridges by injection
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem ridge_count (r : RidgeBarrier R v q M u P Q τ α ε)
    (s : ((M:ℝ)-1)*Q ≤ 1) : False := by
  let _ : Nonempty V := ⟨v.exists_pos.choose⟩
  obtain ⟨y,e⟩ := game_max q r.col
  have p : 0 < brushCol R v y := by linarith only [e]
  obtain ⟨x,g,t⟩ := spread_max (q:=v) (X:=fun x => R (sides x y)) r.size p
  change brushCol R v y ≤ M*v.p x at t
  have b : α ≤ v.p x := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (ridge_error r).1)
    linarith only [e,t,(ridge_error r).2.2.2.1,r.cap]
  have j (z) : ∃ a, R (sides a y) ∧
      (z=y → α ≤ v.p a) ∧ (z≠y → R (sides a z) ∧ α*τ ≤ v.p a) := by
    by_cases d : z=y
    · exact ⟨x,g,fun _ => b,fun c => (c d).elim⟩
    obtain ⟨a,h,k,l⟩ := ridge_bridge r e d
    exact ⟨a,h,fun c => (d c).elim,fun _ => ⟨k,l⟩⟩
  choose F H B U using j
  have inj : Function.Injective F := by
    intro z w o
    by_cases d : z=y
    · by_contra n
      have f : w≠y := by rintro rfl;exact n d
      exact (ridge_tiny r e f (H w) (U w f).1).not_ge (o ▸ B z d)
    by_cases f : w=y
    · exact ((ridge_tiny r e d (H z) (U z d).1).not_ge (o.symm ▸ B w f)).elim
    exact ridge_collision r s e d f (U z d).2 (H z) (U z d).1 (o.symm ▸ (U w f).1)
  have z : brushCol R v y = 1 := by
    have a (i : V) : R (sides i y) := by
      obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj i
      exact H k
    simp [brushCol,brushMark,a,Law.av_const]
  linarith only [z,(ridge_height_at r e).2.2]

end FormalResearch.Discrete.Paths.Fan
