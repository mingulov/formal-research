import FormalResearch.Discrete.FanRidgePeak

/-!
# Accounting exactly for every low deficit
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

theorem ridge_only (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (w : z ≠ y) : brushCol R v z < 1/2 :=
  lt_of_not_ge fun t => by
    linarith only [ridge_more r e w,ridge_thin r t,r.pos]

theorem ridge_height_at (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) :
    rimHigh R v q (α*τ) y ∧ u*τ/2 ≤ brushCol R v y - 1/2 ∧ brushCol R v y ≤ 3/4 := by
  let B := rimLive R v q (α*τ)
  have a := ridge_height r (h:=v.mass B) rfl
  have f : ∀ z, rimHigh R v q (α*τ) z → z=y :=
    fun z g => Classical.byContradiction fun n => (ridge_only r e n).not_ge g.2
  have j : rimHigh R v q (α*τ) y := by
    by_contra b
    have h : v.mass B=0 := by
      apply v.mass_empty
      rintro x ⟨z,g,_⟩
      exact b (f z g ▸ g)
    linarith only [h,a.1,mul_pos (ridge_pos r) r.gap]
  have l : v.mass B ≤ brushCol R v y := by
    apply v.mass_le
    rintro _ ⟨z,g,t⟩
    exact f z g ▸ t
  have b : brushCol R v y ≤ v.mass B := v.mass_le fun x h => ⟨y,j,h⟩
  exact ⟨j,by linarith only [a.1,l],b.trans a.2⟩

def ridgeDebt (R : (Fin 2 → V) → Prop) (v q : Law V) (y z : V) :=
  if z=y then 0 else q.p z*(1/2-brushCol R v z)

theorem ridge_debt (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) :
    (∀ z, 0 ≤ ridgeDebt R v q y z) ∧
    ∑ z, ridgeDebt R v q y z = q.p y*(brushCol R v y-1/2) := by
  constructor
  · intro z
    unfold ridgeDebt
    split_ifs with n
    · exact le_rfl
    exact mul_nonneg (q.nn z) (sub_pos.mpr (ridge_only r e n)).le
  have g (z) : ridgeDebt R v q y z =
      q.p z*(1/2-brushCol R v z) + (if z=y then q.p y*(brushCol R v y-1/2) else 0) := by
    by_cases n : z=y
    · subst z
      simp [ridgeDebt]
      ring
    simp [ridgeDebt,n]
  simp_rw [g]
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
  change q.av (fun z => 1/2-brushCol R v z) + _ = _
  rw [Law.av_sub,Law.av_const,r.col,sub_self,zero_add]

end FormalResearch.Discrete.Paths.Fan
