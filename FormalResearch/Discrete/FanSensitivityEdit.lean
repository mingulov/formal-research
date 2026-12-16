import FormalResearch.Discrete.FanSensitivityPin

/-!
# A weighted edit inequality in arbitrary arity

Discard only assignments losing a constraint, then keep the
entire remaining mass. No coupling of the missing-edge events
is assumed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


theorem supported_union {Z : Type} [Fintype Z] [Fintype E]
    (μ : Law Z) (H : Z → Prop) (F : E → Z → Prop)
    (h : ∀ z, 0 < μ.p z → H z → ∃ i, F i z) :
    μ.mass H ≤ ∑ i, μ.mass (F i) := by
  let v (z : Z) (i : E) := if F i z then (1:ℝ) else 0
  have n (z : Z) (i : E) (_ : i ∈ (univ : Finset E)) : 0 ≤ v z i := by
    unfold v; split <;> norm_num
  change _ ≤ ∑ i, μ.av fun z => v z i
  rw [← av_sum]
  apply av_support_le
  intro z hz
  split
  · rename_i k
    obtain ⟨i,t⟩ := h z hz k
    have e : v z i = 1 := if_pos t
    exact e.symm.le.trans (single_le_sum (n z) (mem_univ i))
  exact sum_nonneg (n z)

def editCharge [Fintype E] (A : Pattern r I E) (P : ℝ) :=
  ∑ i, (P^edgeCost A i)⁻¹

theorem lost_edge_mass [Fintype E] (hp : 0 < P) (h : 0 < W)
    (u : ∀ z, 0 < σ.p z → fits A G z) (g : AcceptsBudget A w P W σ) :
    W * (1-σ.mass (fits A G')) ≤ editCharge A P * Paths.density w (fun z => G z ∧ ¬G' z) := by
  let F (z) := G z ∧ ¬G' z
  have k := supported_union σ (fun z => ¬fits A G' z)
    (fun i z => F (fun j => z j (A j i))) (by
      intro z hz c
      obtain ⟨i,t⟩ := not_forall.mp c
      exact ⟨i,u z hz i,t⟩)
  rw [mass_compl] at k
  refine (mul_le_mul_of_nonneg_left k h.le).trans ?_
  rw [editCharge,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [le_inv_mul_iff₀ (pow_pos hp _),mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (edge_charge g i F) h.le).trans_eq
    (mul_inv_cancel_left₀ h.ne' _)
end FormalResearch.Discrete.Paths.Fan
