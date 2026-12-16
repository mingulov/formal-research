import FormalResearch.Discrete.FanPhaseLoad

/-!
# A necessary constraint for arbitrary target alphabet sizes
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

def phaseCount (t : ℝ) (a M : ℕ) := min M (finiteSize t a)

def phaseRate (d a b M : ℕ) (P t : ℝ) :=
  phasePrice d a b (phaseCount t a M) P

def PhaseOdds (P t : ℝ) := 1 < t ∧ 1-P < t*P ∧ t*P ≤ 1

/-- The target cap can change independently on every member of a family.
Even in an arbitrary larger ambient pattern the displayed rows force this test. -/
theorem phase_necessary (hd : 1 ≤ d) (hp : 0 < P) (pl : P ≤ 1/2) (C : ℝ) :
    ∃ t K : ℝ, PhaseOdds P t ∧ 1 ≤ K ∧
    ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I) (M : ℕ), 1 ≤ M →
      FiniteAt A (3*M) P C → Repeats A U J → J.card = d →
      parents A j = W → i ∈ U → i ∈ W → phaseRate d U.card W.card M P t ≤ K := by
  let D := max 1 C
  let δ := overlapMargin D
  have c : 1 ≤ D := le_max_left _ _
  obtain ⟨n,l,k,_⟩ := overlap_margin D
  obtain ⟨h,t,ε,α,γ,hn,hh,o,ht,lt,tp,e,an,al,ag,ha,gt,f⟩ := phase_tilt hp pl n l
  obtain ⟨N,_,trim⟩ := phase_trim ht an ag d
  refine ⟨t,max 1 (max ((4*D/(δ*P/2*δ))^d*(N:ℝ)^(d-1))
    (max ((8*D/(δ*P*ε))^d) (phaseLoad d D P ε))),⟨ht,lt,tp⟩,le_max_left _ _,?_⟩
  intro I E _ _ A U W J i j M pos v r len hj hi hw
  subst d
  have ne := card_pos.mp hd
  let m := phaseCount t U.card M
  have pm : 1 ≤ m := le_min pos (finite_size ht U.card).1
  have : NeZero m := ⟨Nat.ne_of_gt pm⟩
  have um : m ≤ M := min_le_left _ _
  have zm : m ≤ finiteSize t U.card := min_le_right _ _
  refine le_trans ?_ (le_max_right _ _)
  by_cases b : m ≤ N
  · refine le_trans ?_ (le_max_left _ _)
    exact phase_ternary_load r ne hj hi hw hp pl c n l k
      (phase_weaken v (by omega) (le_max_right _ _)) b
  refine le_trans ?_ (le_max_right _ _)
  rcases le_total (W.card:ℝ) (8*D/(δ*P*ε)) with y|y
  · refine le_trans ?_ (le_max_left _ _)
    have q : (m:ℝ) ≤ t^U.card := (Nat.cast_le.mpr zm).trans (finite_size ht _).2.2
    exact (phase_short hd hp (by linarith) ht tp q W.card).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) y _)
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨a,au,ma,ga⟩ := trim U.card m (lt_of_not_ge b) zm
  obtain ⟨S,s,rfl⟩ := exists_subset_card_eq au
  exact phase_raw_load r ne s hj hi hw hp (by linarith only [pl]) hn.le hh o e (zero_le_one.trans c) k n l
    (phase_weaken v (Nat.mul_le_mul_left _ um) (le_max_right _ _)) y
    an.le al ag.le ha ga ht gt f ma

end FormalResearch.Discrete.Paths.Fan
