import FormalResearch.Discrete.FanSimplex

/-!
# A mean-preserving replacement

Move a little mass from a positive atom to zero and a larger
atom. Compare the gain per unit of mean at a maximizer.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem atom_order {G : (I → V) → ℝ} (best : BestOn w f G)
    {o i j : V} (zero : f o = 0) (live : 0 < w.p i) (a : 0 < f i) (b : f i ≤ f j) :
    f i*(coordinateResponse w G j-coordinateResponse w G o) ≤
      f j*(coordinateResponse w G i-coordinateResponse w G o) := by
  let D (v : V) := (if v = j then f i else 0) +
    (if v = o then f j-f i else 0) - (if v = i then f j else 0)
  have n : ∑ v, D v = 0 := by
    simp only [D,sum_sub_distrib,sum_add_distrib]
    simp
  have e : ∑ v, D v*f v = 0 := by
    simp only [D,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul]
    simp [zero]
    ring
  have jp := a.trans_le b
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v, 0 ≤ w.p v+t*D v := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos live jp)] with t t₀
    intro v
    have q : 0 ≤ (if v = j then f i else 0) + (if v = o then f j-f i else 0) :=
      add_nonneg (by split <;> linarith) (by split <;> linarith)
    by_cases g : v = i
    · have r : -(f j) ≤ D v := by unfold D; rw [if_pos g]; linarith only [q]
      have z := mul_le_mul_of_nonneg_left r t₀.1.le
      subst v
      linarith only [z,(lt_div_iff₀ jp).mp t₀.2]
    · have r : 0 ≤ D v := by unfold D; rwa [if_neg g,sub_zero]
      exact add_nonneg (w.nn _) (mul_nonneg t₀.1.le r)
  have t := variation_nonpositive best D n e h
  simp only [D,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul] at t
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at t
  linarith only [t]

end FormalResearch.Discrete.Paths.Fan
