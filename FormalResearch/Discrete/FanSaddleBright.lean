import FormalResearch.Discrete.FanSaddleOrdinary

/-!
# All nonresidual columns have macroscopic degree and strong crossings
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

theorem saddle_bright (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y)
    (b : saddleMissing R v y z α τ) (f : w ≠ y) (o : w ≠ z) :
    2*(1/2-brushCol R v w) ≤ brushCol R v y-1/2 := by
  have h := saddle_rest r e d b f o
  have j := (saddle_high r e).2.1
  have k := sub_nonneg.mpr e
  have l := sub_nonneg.mpr (saddle_unique r e f).le
  have a : q.p y-q.p z ≤ ε/16 := by
    linarith only [saddle_peak r e,(saddle_more r e d).1]
  have t := mul_le_mul_of_nonneg_right a k
  apply le_of_mul_le_mul_left _ r.pos
  linarith only [h,t,mul_le_mul_of_nonneg_left j r.pos.le,
    mul_le_mul_of_nonneg_right (saddle_more r e f).2.1 l,
    congrArg (fun t => t*τ) r.err,mul_nonneg r.pos.le k]

theorem saddle_connected (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y)
    (b : saddleMissing R v y z α τ) (f : w ≠ y) (o : w ≠ z) :
    1/4 ≤ brushCol R v w ∧
      brushCol R v y-1/2 ≤ 2*v.mass (fun x => R (sides x w) ∧ R (sides x y)) ∧
      ∃ x, R (sides x w) ∧ R (sides x y) ∧
        brushCol R v y-1/2 ≤ 2*M*v.p x := by
  have t := saddle_bright r e d b f o
  have g := spread_overlap v (fun x => R (sides x w)) (fun x => R (sides x y))
  change brushCol R v w + brushCol R v y - 1 ≤ _ at g
  obtain ⟨_,k,h⟩ := saddle_high r e
  have a : 0 < brushCol R v w + brushCol R v y - 1 :=
    by linarith only [t,k,mul_pos (saddle_pos r) r.gap]
  obtain ⟨x,⟨l,n⟩,j⟩ := spread_max r.size (a.trans_le g)
  exact ⟨by linarith only [t,h],by linarith only [t,g],x,l,n,by linarith only [t,g,j]⟩

end FormalResearch.Discrete.Paths.Fan
