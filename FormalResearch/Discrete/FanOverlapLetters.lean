import FormalResearch.Discrete.FanOverlapPivot

/-!
# A rare column and a thin shared type on the critical scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

theorem overlap_letters (ht : 1 ≤ t) (u : 0 < x) (v : x < 1) (e : Q*(2-x) = 1)
    (w : x^t = m) (l : m ≤ 1/16) (a : ℕ) :
    ∃ L H β : ℝ, L ≤ 1 ∧ H ≤ 1 ∧ 1 ≤ L+H ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (1-β)*L+β*H = Q ∧ β/Q^a = m ∧
      ((L+H-1)/Q)^t ≤ 3*m ∧ L/Q = 1-m^2*Q^a/(t*Q) ∧ 0 ≤ L/Q := by
  obtain ⟨g,h,_⟩ := overlap_pivot u v e
  have p : 0 < Q := by linarith
  have n : 0 < m := w ▸ pow_pos u t
  have nt : (0:ℝ) < t := by positivity
  let β := m*Q^a
  let L := Q-β*(m/t)
  let H := L+m/t
  have j := overlap_width ht u v e w l
  have r : 0 ≤ β := by unfold β; positivity
  have b : β ≤ m := mul_le_of_le_one_right n.le (pow_le_one₀ p.le h.le)
  have d : L ≤ Q := sub_le_self _ (mul_nonneg r (by positivity))
  have f : H ≤ 1 := by unfold H; linarith only [d,j]
  have o : 1 ≤ L+H := by
    unfold H L
    linarith only [g,mul_nonneg (show 0 ≤ 1-2*β by linarith only [b,l])
      (show 0 ≤ m/(t:ℝ) by positivity)]
  refine ⟨L,H,β,d.trans h.le,f,o,r,by linarith only [b,l],?_,?_,?_,?_,?_⟩
  · unfold H L
    ring
  · exact mul_div_cancel_right₀ m (pow_pos p _).ne'
  · have k : (L+H-1)/Q ≤ 1 := (div_le_one p).mpr (by linarith only [d,f])
    have q : (t:ℝ)*((L+H-1)/Q-x) ≤ 2*m := by
      apply le_of_mul_le_mul_right _ p
      have z : (t:ℝ)*(m/t) = m := mul_div_cancel₀ _ nt.ne'
      rw [mul_assoc,sub_mul,div_mul_cancel₀ _ p.ne']
      unfold H
      linarith only [mul_le_mul_of_nonneg_left d nt.le,z,
        congrArg (fun a : ℝ => (t:ℝ)*a) e,mul_le_mul_of_nonneg_left g.le n.le]
    linarith only [overlap_lipschitz u.le (div_nonneg (sub_nonneg.mpr o) p.le) k
      (by positivity : 0 ≤ 2*m) q,w]
  · unfold L β
    field_simp
  exact div_nonneg (by linarith only [f,o]) p.le

end FormalResearch.Discrete.Paths.Fan
