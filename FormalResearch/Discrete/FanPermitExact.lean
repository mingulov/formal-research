import FormalResearch.Discrete.FanPermitUpper

/-!
# A unit correlated sampler versus an explicit exponential optimum
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law Bool}

theorem permit_at_least (ha : 3 ≤ a) (h : permitTuned a q P) :
    (2:ℝ)^a*(2*a-1) ≤ 16 * permitCost a P := by
  have n : (3:ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨hp,_,_,v,m⟩ := permit_tuned_interval (by omega) h
  have k : 1 ≤ (P/(1-1/(a:ℝ)))^(a-1) := one_le_pow₀ ((one_le_div v).mpr m)
  have l : 1/4 ≤ P^a := by linarith only [h.1,h.2.2]
  have u := mul_le_mul l k zero_le_one (pow_nonneg hp.le _)
  unfold permitCost permitTax
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left u
    (show (0:ℝ) ≤ 2^a*(2*a-1) from mul_nonneg (by positivity) (by linarith))]

theorem permit_exact [NeZero (2*a)] (ha : 3 ≤ a) (h : permitTuned a q P)
    (r : ClusterRows A U W J i j) (u : U.card = a) (w : W.card = a) (l : J.card = 2*a) :
    Atomic A (permitPriors (2*a) q) permitDifferent 1 ∧
    (∀ C, Spread A (permitPriors (2*a) q) permitDifferent C ↔ permitCost a P ≤ C) ∧
    (∀ {ι : Type} [Fintype ι] {C : ℝ}, Permit A (permitPriors (2*a) q) permitDifferent ι C →
      permitCost a P ≤ Fintype.card ι * C) := by
  have g : 2 ≤ a := by omega
  have hp := (permit_tuned_interval g h).1
  have e := permit_tuned_density h
  have t (C : ℝ) : Spread A (permitPriors (2*a) q) permitDifferent C ↔ permitCost a P ≤ C := by
    constructor
    · intro d
      have b := permit_five_necessary r hp e d
      rw [u,w,l] at b
      exact permit_lower g h b
    · intro c
      refine spread_enlarge (permit_five_sufficient r hp e ?_) c
      rw [u,w,l]
      exact permit_upper ha h
  refine ⟨permit_atomic_unit g h ?_,t,?_⟩
  · intro k
    rw [r.rows]
    split_ifs <;> simp [u,w]
  intro ι _ C m
  exact (t _).mp (permit_upgrade (by rw [e]; exact hp) m)

/-- Only 2a+1 letters, 2a copies and two rows of width a.
A cover of the support of any C-law by L cross-compatible sets
must pay L*C at least the exact optimal independent factor. -/
theorem permit_separation (ha : 3 ≤ a) :
    ∃ (p : Fin 2 → Law (PermitV (2*a))) (R : (Fin 2 → PermitV (2*a)) → Prop)
      (P : ℝ), Paths.density p R = P ∧ 1/2 ≤ P ∧ P^a = P/2 ∧
      (2:ℝ)^a*(2*a-1) ≤ 16 * permitCost a P ∧
      let B := clusterPattern (2*a) (a-1) (a-1)
      Atomic B p R 1 ∧
      (∀ C, Spread B p R C ↔ permitCost a P ≤ C) ∧
      (∀ {ι : Type} [Fintype ι] {C : ℝ}, Permit B p R ι C →
        permitCost a P ≤ Fintype.card ι * C) := by
  let _ : NeZero (2*a) := ⟨by omega⟩
  obtain ⟨q,P,h⟩ := permit_tune (by omega : 2 ≤ a)
  obtain ⟨l,u,w⟩ := cluster_sizes (2*a) (a-1) (a-1)
  have r := cluster_shape (by omega : 1 ≤ 2*a) (le_refl (a-1))
  exact ⟨_,_,P,permit_tuned_density h,h.1,h.2.2,permit_at_least ha h,
    permit_exact ha h r (by omega) (by omega) l⟩

end FormalResearch.Discrete.Paths.Fan
