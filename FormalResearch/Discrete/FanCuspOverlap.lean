import FormalResearch.Discrete.FanCuspSaturation

/-!
# One good row forces each deficient row nearly disjoint from it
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

theorem cusp_last (d : insert w B = univ) (x : V) (n : x ∉ B) : x=w :=
  (mem_insert.mp (show x ∈ insert w B by rw [d];exact mem_univ _)).resolve_right n

theorem cusp_joint (r : CuspBarrier R v q B w u τ δ T)
    (d : insert w B = univ) (x : V) (f : x ∈ B) (y : V) :
    brushCol R v y + τ*(@ite ℝ (R (sides x y) ∧ R (sides w y)) (Classical.propDecidable _) 1 0) ≤
      1-tollMass v B + (tollMass v B-1/2)*tollCount R B y +
        2*(if T y then 1 else 0) := by
  have p := (cusp_error r).1
  have h := (cusp_slack r).2
  have n : 0 ≤ tollMass v B-1/2 := by linarith only [h,p]
  by_cases c : T y
  · have a : tollMass v B ≤ 1 := Law.mass_one _ _
    have b : 0 ≤ tollCount R B y := by unfold tollCount;positivity
    have l : brushCol R v y ≤ 1 := Law.mass_one _ _
    rw [if_pos c]
    split_ifs <;> linarith only [a,l,r.small,mul_nonneg n b]
  rw [if_neg c,mul_zero]
  by_cases g : R (sides x y) ∧ R (sides w y)
  · have j : 1 ≤ tollCount R B y := by
      unfold tollCount
      exact_mod_cast (show 1 ≤ (tollLive R B y).card from
        card_pos.mpr ⟨x,mem_filter.mpr ⟨f,g.1⟩⟩)
    rw [if_pos g]
    linarith only [r.cold y c g.2,mul_le_mul_of_nonneg_left j n]
  rw [if_neg g,mul_zero,add_zero]
  refine cusp_plane r le_rfl y (fun a => ?_)
  rw [add_zero]
  apply v.mass_le
  intro z b
  refine ⟨?_,b⟩
  by_contra i
  have e : R (sides w y) := cusp_last d z i ▸ (show R (sides z y) from b)
  linarith only [a,r.cold y c e,r.gap]

theorem cusp_disjoint (r : CuspBarrier R v q B w u τ δ T)
    (d : insert w B = univ) (l : q.av (tollCount R B) ≤ 1)
    (x : V) (f : x ∈ B) :
    brushRow R q x ≤ 1-brushRow R q w + 2*δ := by
  have g := q.av_le (cusp_joint r d x f)
  rw [Law.av_add,r.col,Law.av_scale,Law.av_add,Law.av_add,Law.av_const,
    Law.av_scale,Law.av_scale] at g
  have i := spread_overlap q (fun y => R (sides x y)) (fun y => R (sides w y))
  change brushRow R q x + brushRow R q w - 1 ≤ _ at i
  have k := r.rare
  rw [Law.mass] at i k
  have n : 0 ≤ tollMass v B-1/2 := by
    linarith only [(cusp_error r).1,(cusp_slack r).2]
  apply le_of_mul_le_mul_left _ r.gap
  linarith only [g,k,mul_le_mul_of_nonneg_left l n,mul_le_mul_of_nonneg_left i r.gap.le]

end FormalResearch.Discrete.Paths.Fan
