import FormalResearch.Discrete.FanSaddleCross

/-!
# Counting bridges locates a residual column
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
variable {u t τ σ ρ ε s x g : ℝ}

def saddleMissing (R : (Fin 2 → V) → Prop) (v : Law V) (y z : V) (α τ : ℝ) :=
  ∀ x, R (sides x y) → R (sides x z) → v.p x < α*τ

theorem saddle_missing (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) :
    ∃ z, z ≠ y ∧ saddleMissing R v y z α τ := by
  unfold saddleMissing
  by_contra! none
  have p : 0 < brushCol R v y := by linarith only [e]
  obtain ⟨x,g,t⟩ := spread_max (q:=v) (X:=fun x => R (sides x y)) r.size p
  change brushCol R v y ≤ M*v.p x at t
  have b : α ≤ v.p x := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (saddle_error r).1)
    linarith only [e,t,(saddle_error r).2.2.2.1,r.cap]
  have j (z) : ∃ a, R (sides a y) ∧
      (z=y → α ≤ v.p a) ∧ (z≠y → R (sides a z) ∧ α*τ ≤ v.p a) := by
    by_cases d : z=y
    · exact ⟨x,g,fun _ => b,fun c => (c d).elim⟩
    obtain ⟨a,h,k,l⟩ := none z d
    exact ⟨a,h,fun c => (d c).elim,fun _ => ⟨k,l⟩⟩
  choose F H B U using j
  have inj : Function.Injective F := by
    intro z w o
    by_cases d : z=y
    · by_contra n
      have f : w≠y := by rintro rfl;exact n d
      exact (saddle_hidden r (saddle_high r e).1 f (H w) (U w f).1).not_ge (o ▸ B z d)
    by_cases f : w=y
    · exact ((saddle_hidden r (saddle_high r e).1 d (H z) (U z d).1).not_ge (o.symm ▸ B w f)).elim
    exact saddle_collision r e d f (U z d).2 (H z) (U z d).1 (o.symm ▸ (U w f).1)

  obtain ⟨w,d,a,_⟩ := saddle_macro r
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj w
  have u := saddle_cold r d a (saddle_high r e).1.1 (H i)
  linarith only [e,u,r.gap]

theorem saddle_residual (r : SaddleWall R v q M u P Q τ α ε)
    (b : saddleMissing R v y z α τ) :
    brushCol R v y + brushCol R v z - 1 ≤ M*(α*τ) := by
  apply (spread_overlap v (fun x => R (sides x y)) (fun x => R (sides x z))).trans
  apply le_trans _ (cusp_rare r.size v (mul_pos r.cost r.gap).le)
  exact v.mass_le fun x t => b x t.1 t.2

end FormalResearch.Discrete.Paths.Fan
