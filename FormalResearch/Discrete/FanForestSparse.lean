import FormalResearch.Discrete.FanForestExact

/-!
# The sparse boundary for a forest of stars

At vanishing density every component has a polynomial cost.
The same parameter q controls all components at once.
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


def boundaryFactor (d : ℕ) (q : ℝ) := if 2 ≤ d then 1-q+q^d else 1

def forestBoundary (D : Pattern 2 I E) (q : ℝ) :=
  ∏ i, boundaryFactor (children D i).card q

def upperFactor (d : ℕ) (P q : ℝ) := if 2 ≤ d then (1-q)/(1-P*q)+q^d else 1

theorem boundary_pos (d : ℕ) (n : 0 ≤ q) (l : q ≤ 1) : 0 < boundaryFactor d q := by
  unfold boundaryFactor
  split
  · rcases l.eq_or_lt with z|z
    · simp [z]
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr z) (pow_nonneg n _)
  · exact zero_lt_one

theorem boundary_le (d : ℕ) (n : 0 ≤ q) (l : q ≤ 1) : boundaryFactor d q ≤ 1 := by
  unfold boundaryFactor
  split
  · linarith only [pow_le_of_le_one (n:=d) n l (by omega)]
  · exact le_rfl

theorem share_quotients (hp : 0 < P) (pl : P < 1) (l : q ≤ 1) :
    universalShare P q/P = (1-q)/(1-P*q) ∧
    (1-universalShare P q)/P = (1-P)/(P*(1-P*q)) := by
  have t := sub_pos.mpr ((mul_le_of_le_one_right hp.le l).trans_lt pl)
  unfold universalShare
  constructor <;> field_simp
  ring

theorem boundary_trap (d : ℕ) (hp : 0 < P) (pl : P < 1) (n : 0 ≤ q) (l : q ≤ 1) :
    boundaryFactor d q ≤ orValue d P q ∧ orValue d P q ≤ upperFactor d P q := by
  by_cases hd : 2 ≤ d
  · have one := boundary_le d n l
    have t := sub_pos.mpr ((mul_le_of_le_one_right hp.le l).trans_lt pl)
    obtain ⟨a,b⟩ := share_quotients hp pl l
    have z := sub_nonneg.mpr l
    have u := sub_nonneg.mpr (pow_le_of_le_one (n:=d) n l (by omega))
    simp only [orValue,upperFactor,hd,ite_true,orCost,a,b]
    refine ⟨le_min one ?_,(min_le_right _ _).trans (add_le_add_right (min_le_left _ _) _)⟩
    rw [boundaryFactor,if_pos hd,← min_add_add_left]
    apply le_min
    · apply add_le_add_left
      exact (le_div_iff₀ t).mpr (mul_le_of_le_one_right z (sub_le_self _ (mul_nonneg hp.le n)))
    · field_simp
      rw [mul_comm q P,le_div_iff₀ t]
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg P) z) u,
        mul_nonneg (sq_nonneg (1-P)) (pow_nonneg n d)]
  simp [boundaryFactor,orValue,upperFactor,hd]

theorem boundary_cont (D : Pattern 2 I E) : Continuous (forestBoundary D) := by
  apply continuous_finsetProd (f:=fun i => boundaryFactor (children D i).card) univ
  intro i _
  unfold boundaryFactor
  by_cases h : 2 ≤ (children D i).card <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem upper_zero (d : ℕ) (q : ℝ) :
    Tendsto (fun p => upperFactor d p q) (𝓝[>] (0:ℝ)) (𝓝 (boundaryFactor d q)) := by
  have h : ContinuousAt (fun p => upperFactor d p q) (0:ℝ) := by
    unfold upperFactor
    by_cases h : 2 ≤ d <;> simp only [h,ite_true,ite_false] <;> fun_prop (disch:=norm_num)
  have f : upperFactor d 0 q = boundaryFactor d q := by simp [upperFactor,boundaryFactor]
  rw [← f]
  exact h.continuousWithinAt
end FormalResearch.Discrete.Paths.Fan
