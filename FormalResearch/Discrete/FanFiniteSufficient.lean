import FormalResearch.Discrete.FanFiniteUpper

/-!
# Subcritical joint sufficiency and critical sufficiency at each density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x η : ℝ}

theorem finite_below (ht : 1 ≤ t) (nx : 1 < x) (hp : 0 < P) (l : P ≤ 1/(1+t))
    (z : x^d*finiteBound d t ≤ 1) : (P*x)^d*t^(d-1) ≤ 1 := by
  rw [mul_comm P x,mul_pow, mul_assoc]
  refine le_trans ?_ z
  unfold finiteBound
  gcongr

theorem finite_uniform_rate (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d)
    (nx : 1 < x) (z : x^d*finiteBound d t < 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ ∀ P : ℝ, 0 < P → P ≤ 1 → FiniteRate d t x η P := by
  obtain ⟨η,n,l,y⟩ := finite_room z
  refine ⟨η,n,l,?_⟩
  intro P hp pl
  rcases le_or_gt P (1/(1+t)) with h|h
  · exact Or.inl (finite_below ht.le nx hp h z.le)
  right
  refine le_trans ?_ y
  exact mul_le_mul_of_nonneg_left (add_le_add_left (finite_switch hd ht lt h pl).le _)
    (by positivity)

theorem finite_sufficient (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d)
    (nx : 1 < x) (kc : 1 ≤ K) (z : x^d*finiteBound d t < 1) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → J.card = d →
      (W.card:ℝ) ≤ K*x^U.card → FiniteAll A (3*finiteSize t U.card) C := by
  obtain ⟨η,n,l,y⟩ := finite_uniform_rate hd ht lt nx z
  refine ⟨finitePrice d t x K η,?_⟩
  intro I E _ _ A U W J i j r m b P hp V _ card p R e
  subst d
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  exact finite_upper r hd ht.le nx kc b n l hp (y P hp pl) card p R e

theorem finite_at_rate (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d)
    (nx : 1 < x) (z : x^d*finiteBound d t ≤ 1) (hp : 0 < P) (pl : P ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ FiniteRate d t x η P := by
  rcases le_or_gt P (1/(1+t)) with h|h
  · exact ⟨1/8,by norm_num,le_rfl,Or.inl (finite_below ht.le nx hp h z)⟩
  have a := (mul_lt_mul_of_pos_left (finite_switch hd ht lt h pl)
    (show 0 < x^d by positivity)).trans_le z
  obtain ⟨η,n,l,y⟩ := finite_room a
  exact ⟨η,n,l,Or.inr y⟩

theorem finite_at_sufficient (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d)
    (nx : 1 < x) (kc : 1 ≤ K) (z : x^d*finiteBound d t ≤ 1) (hp : 0 < P) (pl : P ≤ 1) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → J.card = d →
      (W.card:ℝ) ≤ K*x^U.card → FiniteAt A (3*finiteSize t U.card) P C := by
  obtain ⟨η,n,l,y⟩ := finite_at_rate hd ht lt nx z hp pl
  refine ⟨finitePrice d t x K η,?_⟩
  intro I E _ _ A U W J i j r m b
  subst d
  exact finite_upper r hd ht.le nx kc b n l hp y

end FormalResearch.Discrete.Paths.Fan
