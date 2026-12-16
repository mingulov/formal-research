import FormalResearch.Discrete.FanSaddlePair

/-!
# Two peaks would cover a good row twice or miss too much mass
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

theorem saddle_unique (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) : brushCol R v z < 1/2 := by
  by_contra! f
  have h := (saddle_more r f d.symm).2.2.1
  have k := (saddle_more r e d).2.2.1
  obtain ⟨w,l,a,b⟩ := saddle_macro r
  have i : ¬R (sides w y) := fun t => by
    linarith only [saddle_cold r l a h t,r.gap,e]
  have j : ¬R (sides w z) := fun t => by
    linarith only [saddle_cold r l a k t,r.gap,f]
  have g : brushCol R v y + brushCol R v z + v.mass (fun x => x=w) ≤
      1 + v.mass (fun x => v.p x < α) := by
    unfold brushCol Law.mass
    conv_rhs => lhs;rw [← v.av_const 1]
    rw [← Law.av_add,← Law.av_add,← Law.av_add]
    apply v.av_le
    intro x
    by_cases n : x=w
    · subst x
      simp [brushMark,i,j]
      split_ifs <;> norm_num
    by_cases t : R (sides x y)
    · by_cases o : R (sides x z)
      · have p := saddle_hidden r ⟨h,e⟩ d t o
        norm_num [brushMark,t,o,n,p]
      simp [brushMark,t,o,n]
      split_ifs <;> norm_num
    by_cases o : R (sides x z) <;> simp [brushMark,t,o,n] <;> split_ifs <;> norm_num
  rw [Law.mass_single] at g
  linarith only [g,b,e,f,cusp_rare r.size v r.cost.le]

theorem saddle_high (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) :
    rimHigh R v q (α*τ) y ∧ u*τ/2 ≤ brushCol R v y-1/2 ∧ brushCol R v y ≤ 3/4 := by
  let B := rimLive R v q (α*τ)
  have a := saddle_height r (h:=v.mass B) rfl
  have f : ∀ z, rimHigh R v q (α*τ) z → z=y :=
    fun z g => Classical.byContradiction fun n => (saddle_unique r e n).not_ge g.2
  have j : rimHigh R v q (α*τ) y := by
    by_contra b
    have h : v.mass B=0 := by
      apply v.mass_empty
      rintro x ⟨z,g,_⟩
      exact b (f z g ▸ g)
    linarith only [h,a,mul_pos (saddle_pos r) r.gap]
  have l : v.mass B ≤ brushCol R v y := by
    apply v.mass_le
    rintro _ ⟨z,g,t⟩
    exact f z g ▸ t
  have b : brushCol R v y ≤ v.mass B := v.mass_le fun x h => ⟨y,j,h⟩
  exact ⟨j,by linarith only [a,l],b.trans (saddle_bulk r (h:=v.mass B) rfl).2⟩

end FormalResearch.Discrete.Paths.Fan
