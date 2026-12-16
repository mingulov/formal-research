import FormalResearch.Discrete.FanClusterScalar

/-!
# Cancellations for rare high columns
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {ε : ℝ}

/-- An exact cancellation: no a-dependent slack is hidden here. -/
theorem cluster_rare (hd : 2 ≤ d) (hp : 0 < P) (hh : 0 < h)
    (nq : 0 < Q) (n : 0 < δ) (l : δ ≤ 1/16)
    (v : (Q*(1+ε))^d ≤ P*h^(d-1))
    (w : 0 ≤ D) (u : D ≤ P*(1+ε)) (a : ℕ) :
    (h*(D/h)^d)^a*(δ*Q^a)^d / P^(a*d+a) ≤ δ := by
  have f : h*(D/h)^d*Q^d ≤ P^d*P := by
    have j : (Q*D)^d ≤ P^d*(P*h^(d-1)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left v (pow_nonneg hp.le _))
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left u nq.le]
    rw [mul_assoc,← mul_pow,mul_comm (D/h),← mul_div_assoc,div_pow,← mul_div_assoc,
      div_le_iff₀ (pow_pos hh _)]
    have e : h^d = h^(d-1)*h := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left j hh.le]
  rw [div_le_iff₀ (pow_pos hp _),mul_pow δ,← pow_mul,mul_comm a d,pow_mul,
    mul_left_comm _ (δ^d),← mul_pow,pow_add,pow_mul,← mul_pow]
  exact mul_le_mul (by simpa using (pow_le_pow_of_le_one n.le
      (show δ ≤ 1 by linarith) (show 1 ≤ d by omega))) (pow_le_pow_left₀ (by positivity) f _)
    (by positivity) n.le

theorem cluster_pressure (hp : 0 < P) (pl : P ≤ 1/2)
    (hh : h = 1-P+δ*P) (n : 0 < δ) (l : δ ≤ 1/16)
    (nq : 0 < Q) (lq : Q < 1) (ne : 0 < ε) (le : ε ≤ δ)
    (a : ℕ) :
    ∃ β D L : ℝ, β = δ*Q^a ∧ 0 ≤ β ∧ β ≤ 1 ∧
      0 ≤ D ∧ D ≤ h ∧ D ≤ P*(1+ε) ∧
      L ≤ 1 ∧ 1 ≤ L+h ∧ (1-β)*L+β*D = P ∧
      (L+h-1)/P ≤ δ ∧ L/P = 1-β*ε ∧ 0 ≤ 1-β*ε := by
  let β := δ*Q^a
  have b : 0 < β := by unfold β; positivity
  have s : β ≤ 1 := (mul_le_of_le_one_right n.le (pow_le_one₀ nq.le lq.le)).trans
    (by linarith only [l])
  have e := mul_le_of_le_one_left ne.le s
  have g : 0 ≤ 1-β*ε := by linarith only [e,le,l]
  have u := mul_nonneg b.le ne.le
  refine ⟨β,P*(1+(1-β)*ε),P*(1-β*ε),rfl,b.le,s,
    mul_nonneg hp.le (by nlinarith only [e]),?_,?_,?_,?_,by ring,?_,?_,g⟩
  · linarith only [mul_le_mul_of_nonneg_left le hp.le,mul_nonneg hp.le u,hh,pl]
  · linarith only [mul_nonneg hp.le u]
  · linarith only [pl,mul_nonneg hp.le u]
  · linarith only [hh,mul_le_mul_of_nonneg_left (e.trans le) hp.le]
  · rw [div_le_iff₀ hp]
    linarith only [hh,mul_nonneg hp.le u]
  · field_simp

end FormalResearch.Discrete.Paths.Fan
