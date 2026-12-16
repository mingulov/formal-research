import FormalResearch.Discrete.FanTollBase

/-!
# Full-support witnesses with explicit exponential loss
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

theorem toll_rate_witness (v : 1 ≤ a) (c : m = 2^a+1) :
    ∃ q : Fin 2 → Law (Option (Fin m)),
      Paths.density q (tollMatch m) = 1/2 ∧
      (∀ i x, 0 < (q i).p x) ∧
      ∀ x y, tollMatch m (sides x y) →
        tollBase (2^a) * brushRow (tollMatch m) (q 0) x ≤ (1/2)^a ∨
        tollBase (2^a) * brushCol (tollMatch m) (q 1) y ≤ 1/2 := by
  have l : (2:ℝ) ≤ 2^a := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) v
  have w : (m:ℝ)=2^a+1 := by exact_mod_cast c
  have n : NeZero m := ⟨by rw [c];positivity⟩
  have z : (0:ℝ)<m := by rw [w];positivity
  obtain ⟨h,β,i,o,g,b,e,u,t⟩ := toll_rate_ingredients l
  rw [← w] at e u t
  have m' : 0 ≤ 1-h := sub_nonneg.mpr o.le
  have q : 1-h ≤ 1 := by linarith only [i]
  let s := tollLaw m (1-h) m' q
  let r := tollLaw m β g.le b.le
  have f (a : ℝ) (l : 0 ≤ a) (j : a ≤ 1) (p : 0 < a) (u : a < 1) :
      ∀ x, 0 < (tollLaw m a l j).p x := by
    rintro (_|_)
    · exact p
    exact div_pos (sub_pos.mpr u) z
  refine ⟨sides s r,?_,?_,?_⟩
  · refine (toll_density m m' q g.le b.le).trans ?_
    rw [sub_sub_cancel]
    exact e
  · intro j
    fin_cases j
    · exact f β g.le b.le g b
    exact f (1-h) m' q (by linarith only [o]) (by linarith only [i])
  intro x y a'
  change _ * brushRow _ r x ≤ _ ∨ _ * brushCol _ s y ≤ _
  cases y with
  | none =>
    cases x with
    | none => exact ((show (none : Option (Fin m)) ≠ none from a') rfl).elim
    | some x =>
      left
      unfold r
      rw [toll_row,div_pow,one_pow]
      exact u
  | some y =>
    right
    unfold s
    rw [toll_column_low,sub_sub_cancel]
    exact t.le

/-- With x = 2^a, a full-support target on exactly x+2 letters
forces the displayed exponential rate. The exponent is min(d,b−1)
when b is the actual long width. No optimality of the base is claimed. -/
theorem toll_rate (v : 1 ≤ a) :
    ∃ q : Fin 2 → Law (Option (Fin (2^a+1))),
      Paths.density q (tollMatch (2^a+1)) = 1/2 ∧
      (∀ i x, 0 < (q i).p x) ∧ 1 < tollBase (2^a) ∧
      ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b → ∀ C : ℝ,
        Atomic (clusterPattern d (a-1) b) q (tollMatch (2^a+1)) C →
          tollBase (2^a)^min d b ≤ (2^a+2:ℝ)^2*C := by
  have l : (2:ℝ) ≤ 2^a := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) v
  obtain ⟨q,e,h,f⟩ := toll_rate_witness v rfl
  refine ⟨q,e,h,toll_base_one l,?_⟩
  intro d b s w C c
  obtain ⟨x,y,z⟩ := cluster_sizes d (a-1) b
  have t := game_loss (cluster_shape s w) (by norm_num) e c (toll_base_one l)
    (by rw [y,Nat.sub_add_cancel v];exact fun x y g _ _ => f x y g)
  rw [x,z,Nat.add_sub_cancel,Fintype.card_option,Fintype.card_fin] at t
  push_cast at t
  rwa [show (2:ℝ)^a+1+1=2^a+2 by ring] at t

end FormalResearch.Discrete.Paths.Fan
