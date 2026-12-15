import FormalResearch.Discrete.FanMixedGap

/-!
# Mixed control certificates

The certificate states an exact mixed optimum and a positive
quadratic gap. The fork at density 3/5 also has this property,
even though it lies beyond the general sufficient inequality.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


def MixedControl (d : ℕ) (P u W A : ℝ) :=
  0 < u ∧ u < 1 ∧ 0 < W ∧ 0 < A ∧ mixedBranch d P u = W ∧
  ∀ q ∈ Set.Icc (0:ℝ) 1, W + A*(q-u)^2 ≤ orValue d P q

theorem mixed_control (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (dense : ((d:ℝ)-1)*(1-P) ≤ P^2) (t : MixedContact d P u) :
    MixedControl d P u (1-mixedGap d P u) (mixedGap d P u) := by
  obtain ⟨e,n,l⟩ := mixed_attains hd hp pl t
  refine ⟨t.1,t.2.1,sub_pos.mpr l,n,e,?_⟩
  rintro q ⟨qn,ql⟩
  have v := mixed_quadratic hd hp pl t qn ql
  have f : 1-mixedGap d P u + mixedGap d P u*(q-u)^2 ≤ 1 := by
    have m : (q-u)^2 ≤ 1 := by
      nlinarith only [mul_nonneg (by linarith [t.2.1] : 0 ≤ 1+(q-u))
        (by linarith [t.1] : 0 ≤ 1-(q-u))]
    linarith only [mul_le_of_le_one_right n.le m]
  rw [orValue,if_pos hd,orCost,← min_add_add_left]
  refine le_min f (le_min ?_ v)
  rcases later_or_mixed hd hp pl dense qn ql with j|j
  · exact v.trans j
  · exact f.trans j

theorem mixed_fork : MixedControl 2 (3/5) (1/3) (25/27) (1/135) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num [mixedBranch,universalShare],?_⟩
  rintro q ⟨qn,ql⟩
  have t := show MixedContact 2 (3/5) (1/3) by norm_num [MixedContact,touch]
  have v := mixed_quadratic (by decide : 2 ≤ 2) (by norm_num) (by norm_num) t qn ql
  have m : (q-1/3)^2 ≤ 1 := by nlinarith
  norm_num [mixedGap] at v
  have u : 25/27+(1/135)*(q-1/3)^2 ≤ 25/27+1/135 := by linarith
  rw [orValue,if_pos le_rfl,orCost,← min_add_add_left]
  refine le_min (by linarith) (le_min (u.trans ?_) ?_)
  · let a := universalShare (3/5) q
    have dp : 0 < 1-(3/5)*q := by linarith
    have z : a*(1-3/5*q) = 3/5-3/5*q := div_mul_cancel₀ _ dp.ne'
    apply le_of_mul_le_mul_right _ dp
    linarith only [z,mul_nonneg (sub_nonneg.mpr ql) (sq_nonneg (9*q-3)),qn]
  · refine le_trans ?_ v
    linarith only [sq_nonneg (q-1/3)]

theorem control_value (hd : 2 ≤ d) (b : MixedControl d P u W A) :
    orValue d P u = W := by
  have f := b.2.2.2.2.2 u ⟨b.1.le,b.2.1.le⟩
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at f
  refine le_antisymm ?_ f
  rw [orValue,if_pos hd,orCost,← min_add_add_left]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans_eq b.2.2.2.2.1)
end FormalResearch.Discrete.Paths.Fan
