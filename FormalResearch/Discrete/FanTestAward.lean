import FormalResearch.Discrete.FanTestSlab

/-!
# Top up exactly the common full words

Outside words are all included for ordinary rows. Each
common word is assigned to some rows of total earlier mass P.
Assignments can depend on the word.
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


variable {m : ℕ}


variable {F₀ : V → Prop} {G₀ : V → V → Prop} {v₁ v₂ : V} {α₁ β₁ : Law V} {w₁ : I → V}



variable {E₀ : V → Prop} {A₀ : V → (I → V) → Prop} {X₀ : V → Law (I → V)}

def awardSet (J : Finset I) (G : V → V → Prop) (F : V → Prop)
    (A : V → (I → V) → Prop) (i : V) (x : I → V) :=
  if acceptsPin F J x then A i x else acceptsPin (G i) J x

def awardShare (J : Finset I) (β : Law V) (P : ℝ)
    (G : V → V → Prop) (F E : V → Prop) (A : V → (I → V) → Prop) (i : V) :=
  if E i then 1 else retainSlab β J P (awardSet J G F A i)

def awardPlan (J : Finset I) (β : Law V) (G : V → V → Prop) (F E : V → Prop)
    (A : V → (I → V) → Prop) (X : V → Law (I → V)) (i : V) :=
  if E i then X i else restrictLaw (iid I β) (awardSet J G F A i)

def AwardValue (J : Finset I) (α : Law V) (F E : V → Prop)
    (A : V → (I → V) → Prop) (P : ℝ) :=
  ∀ x, acceptsPin F J x → ∑ i, (if E i then 0 else α.p i) * (if A i x then 1 else 0) = P

def AwardValid (J : Finset I) (G : V → V → Prop) (F E : V → Prop)
    (A : V → (I → V) → Prop) :=
  ∀ i, ¬E i → ∀ x, acceptsPin F J x → A i x → acceptsPin (G i) J x

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem award_valid (v : AwardValid J G₀ F E₀ A₀) (n : ¬E₀ v₁) :
    ∀ x, awardSet J G₀ F A₀ v₁ x → acceptsPin (G₀ v₁) J x := by
  intro x
  unfold awardSet
  split
  next t => exact v _ n x t
  exact id

theorem award_split (β : Law V) (J : Finset I) (G : V → V → Prop)
    (F : V → Prop) (A : V → (I → V) → Prop) (i : V) :
    retainSlab β J P (awardSet J G F A i) =
      exitFraction β (G i) F P J.card +
      retainSlab β J P (fun x => acceptsPin F J x ∧ A i x) := by
  unfold retainSlab exitFraction
  rw [← escape_iid,← add_div]
  congr 1
  unfold Law.mass
  rw [← Law.av_add]
  apply Law.av_congr
  intro x _
  by_cases a : acceptsPin F J x <;> simp [awardSet,escapes,a]

theorem award_weighted (h : AwardValue J α₁ F E₀ A₀ P) {Y : (I → V) → Prop}
    (b : ∀ x, Y x → acceptsPin F J x) (μ : Law (I → V)) :
    ∑ i, (if E₀ i then 0 else α₁.p i) * μ.mass (fun x => Y x ∧ A₀ i x) =
    P*μ.mass Y := by
  unfold Law.mass Law.av
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases t : Y x
  · simp only [t,true_and,if_true,mul_one]
    rw [mul_comm P,← h x (b x t),mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp [t]
end FormalResearch.Discrete.Paths.Fan
