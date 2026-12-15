import FormalResearch.Discrete.FanPrescribedExact

/-!
# A two-leaf price detecting exact bisection

At density 3/5 one cost branch is strictly too large and the
other differs from 25/27 by a positive multiple of a square.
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


theorem single_star_forest (r : Rectangle D {i} J) :
    DisjointStars D ∧ ∀ P q : ℝ, forestValue D P q = orValue J.card P q := by
  constructor
  · intro j
    rw [r.2.2]
    split <;> simp
  intro P q
  have t : children D i = J := by
    ext j
    rw [child_iff,r.2.2]
    split <;> simp_all
  rw [forestValue,prod_eq_single i, t]
  · intro j _ n
    have e : children D j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v h
      rw [child_iff,r.2.2] at h
      split at h <;> simp [n] at h
    simp [e,orValue]
  · simp

theorem half_cost (qn : 0 ≤ q) (ql : q ≤ 1) :
    25/27 ≤ orValue 2 (3/5) q ∧ (orValue 2 (3/5) q = 25/27 ↔ q = 1/3) := by
  let a := universalShare (3/5) q
  have dp : 0 < 1-(3/5)*q := by linarith
  have u : a*(1-3/5*q) = 3/5-3/5*q := div_mul_cancel₀ _ dp.ne'
  have e : (1-a)*(1-3/5*q) = 2/5 := by linarith only [u]
  have j : 25/27 < a/(3/5)+q^2 := by
    apply lt_of_mul_lt_mul_right _ dp.le
    linarith only [u,mul_nonneg (sub_nonneg.mpr ql) (sq_nonneg (9*q-3)),qn]
  let T := a/(3/5)+(1-a)/(3/5)*q^2
  have m : (T-25/27)*(1-3/5*q) = 2/27*(3*q-1)^2 := by
    unfold T
    linarith only [u,congrArg (fun x : ℝ => x*q^2) e]
  have t : 25/27 ≤ T := sub_nonneg.mp
    ((mul_nonneg_iff_of_pos_right dp).mp (m.ge.trans' (by positivity)))
  have eq : T = 25/27 ↔ q = 1/3 := by
    constructor
    · intro h
      rw [h,sub_self,zero_mul] at m
      nlinarith
    · intro h
      rw [h] at m
      norm_num at m
      linarith
  change 25/27 ≤ min 1 (a/(3/5)+min (q^2) ((1-a)/(3/5)*q^2)) ∧
    (min 1 (a/(3/5)+min (q^2) ((1-a)/(3/5)*q^2)) = 25/27 ↔ q = 1/3)
  rw [← min_add_add_left,← eq]
  change 25/27 ≤ min 1 (min _ T) ∧ (min 1 (min _ T) = 25/27 ↔ T = 25/27)
  constructor
  · exact le_min (by norm_num) (le_min j.le t)
  constructor
  · intro h
    exact t.eq_or_lt.resolve_right (fun k => (lt_min (by norm_num) (lt_min j k)).ne h.symm) |>.symm
  · intro h
    rw [h,min_eq_right j.le,min_eq_right (by norm_num)]
end FormalResearch.Discrete.Paths.Fan
