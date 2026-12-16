import FormalResearch.Discrete.FanRimUnique

/-!
# One peak cannot pay for both kinds of deficit
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem rim_peak (r : RimBarrier R v q M u τ α)
    (e : h = v.mass (rimLive R v q (α*τ))) :
    ∃ y, q.p y < u ∧ 1/2 ≤ brushCol R v y ∧ brushCol R v y ≤ h := by
  let _ : Nonempty V := ⟨q.exists_pos.choose⟩
  obtain ⟨y,b⟩ := game_max q r.col
  refine ⟨y,?_,b,?_⟩
  · by_contra! j
    linarith only [b,rim_large r e j,(rim_height r e).1,
      mul_le_mul_of_nonneg_right (rim_error r).2.2.2.1 r.gap.le,mul_pos r.pos r.gap]
  rw [e]
  exact v.mass_le fun x p => ⟨y,⟨rim_funded r y,b⟩,p⟩

theorem rim_impossible (r : RimBarrier R v q M u τ α) : False := by
  let h := v.mass (rimLive R v q (α*τ))
  obtain ⟨y,a,b,c⟩ := rim_peak r (h:=h) rfl
  obtain ⟨z,f,g⟩ := rim_max r
  have d : y ≠ z := fun e => a.not_ge (e.symm ▸ f)
  have j := rim_large r (h:=h) rfl f
  have mp := mul_pos (rim_error r).2.1 r.gap
  have p : q.av (brushCol R v) ≤ q.av (fun i =>
      (1/2-τ+M*(α*τ)) + (h-1/2+τ)*(@ite ℝ (i=y) (Classical.propDecidable _) 1 0) +
        (1/2-h+τ)*(@ite ℝ (i=z) (Classical.propDecidable _) 1 0)) := by
    apply q.av_le
    intro i
    by_cases uy : i=y
    · subst i
      rw [if_pos rfl,if_neg d]
      linarith only [c,mp]
    rw [if_neg uy]
    by_cases vz : i=z
    · subst i
      rw [if_pos rfl]
      linarith only [j]
    rw [if_neg vz]
    have k : brushCol R v i < 1/2-τ := lt_of_not_ge fun t =>
      uy (rim_unique r t (by linarith only [b,r.gap]))
    linarith only [k,mp]
  rw [r.col,Law.av_add,Law.av_add,Law.av_const,Law.av_scale,Law.av_scale] at p
  have l := (q.mass_single y)
  have k := (q.mass_single z)
  rw [Law.mass] at l k
  rw [l,k] at p
  have s := mul_le_mul_of_nonneg_right (a.le.trans f)
    (by linarith only [b,c] : 0 ≤ h-1/2)
  have i := mul_le_mul_of_nonneg_right
    (by linarith only [a,g,r.cap] : q.p y + q.p z ≤ 5/8) r.gap.le
  have o := mul_le_mul_of_nonneg_right (rim_error r).2.2.2.1 r.gap.le
  linarith only [p,s,i,o,r.gap,mul_le_mul_of_nonneg_right r.cap r.gap.le]

end FormalResearch.Discrete.Paths.Fan
