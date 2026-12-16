import FormalResearch.Discrete.FanFiniteAdjustRate

/-!
# A single density just above the critical point tests the growth rate
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ}

theorem finite_density_test (hd : 1 ≤ d) (ht : 1 < t)
    (c : 0 ≤ C) (p : 1/(1+t) < P) (pl : P < 1)
    (v : t*P ≤ 1) (w : C*(P+t*P-1) ≤ P/8) :
    ∃ x K : ℝ, 1 < x ∧ x^d*finiteBound d t < 1 ∧ 1 ≤ K ∧
    ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I),
      FiniteAt A (3*finiteSize t U.card) P C → Repeats A U J → J.card = d →
      parents A j = W → i ∈ U → i ∈ W → (W.card:ℝ) ≤ K*x^U.card := by
  have tp := zero_lt_one.trans ht
  have hp := (by positivity : 0 < 1/(1+t)).trans p
  let δ := (P+t*P-1)/P
  have n : 0 < δ := div_pos (by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 1+t)).mp p]) hp
  have o : P+t*P-1 = δ*P := (div_mul_cancel₀ _ hp.ne').symm
  have k : C*δ ≤ 1/8 := by
    rw [show C*δ = C*(P+t*P-1)/P by unfold δ; rw [mul_div_assoc],div_le_iff₀ hp]
    linarith only [w]
  obtain ⟨Q,ε,α,γ,q,l,i,e,an,al,g,f,ha,z⟩ := finite_tilt hd ht p pl v
  obtain ⟨u,y,b,j,s⟩ := finite_factor hd c hp n e
  obtain ⟨K,kc,tb⟩ := finite_adjust_rate ht an g f q.le l.le z
  refine ⟨Q⁻¹,max 1 (K*(4*C/(u*ε))),(one_lt_inv₀ q).mpr l,?_,le_max_left _ _,?_⟩
  · rw [inv_pow,mul_comm,← div_eq_mul_inv,div_lt_one (pow_pos q _)]
    exact i
  intro I E _ _ A U W J i' j' h r len hj hi hw
  subst d
  obtain ⟨Z,G,nz,lz,ag,gap,cl,zt,bq⟩ := tb U.card
  have : NeZero (finiteSize t U.card) := ⟨Nat.ne_of_gt (finite_size ht U.card).1⟩
  have m := finite_load r (card_pos.mp hd) hj hi hw hp pl.le (mul_pos tp hp).le v o e c k
    y b j h an.le al ag ha gap cl nz lz zt s
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos q _)]
  refine le_trans ?_ (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left bq (Nat.cast_nonneg W.card),
    mul_le_mul_of_nonneg_left m (zero_le_one.trans kc)]

theorem finite_necessary (hd : 1 ≤ d) (ht : 1 < t) (C : ℝ) :
    ∃ x K P : ℝ, 1 < x ∧ x^d*finiteBound d t < 1 ∧ 1 ≤ K ∧ 1/(1+t) < P ∧ t*P ≤ 1 ∧
    ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I),
      FiniteAt A (3*finiteSize t U.card) P C → Repeats A U J → J.card = d →
      parents A j = W → i ∈ U → i ∈ W → (W.card:ℝ) ≤ K*x^U.card := by
  have c := le_max_left (0:ℝ) C
  obtain ⟨δ,P,n,k,p,pl,v,o⟩ := finite_sector c ht
  have hp := (by positivity : 0 < 1/(1+t)).trans p
  obtain ⟨x,K,a,b,g,h⟩ := finite_density_test hd ht c p pl v
    (by rw [o,← mul_assoc]; linarith only [mul_le_mul_of_nonneg_right k hp.le])
  refine ⟨x,K,P,a,b,g,p,v,?_⟩
  intro I E _ _ A U W J i j t
  exact h A U W J i j (fun l p R d => enlarge (t l p R d) (le_max_right _ _))

end FormalResearch.Discrete.Paths.Fan
