import FormalResearch.Discrete.FanTriangularCore

/-!
# One lower bound for all signed scores

The size threshold and both constants are independent of
all coefficients, even when they vary with the table size.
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

variable {H₁ H₂ : (Fin 2 → X) → Prop} {M : Finset ((X ⊕ Y) × (X ⊕ Y))}


variable {m : ℕ}


theorem score_normalize {v : Mobile m P → ℝ} (t : 0 < scoreSize v) :
    scoreSize (fun i => v i / scoreSize v) = 1 := by
  change (∑ i, |v i / scoreSize v|) = 1
  simp only [abs_div,abs_of_pos t,← sum_div]
  exact div_self t.ne'

theorem score_div (v : Mobile m P → ℝ) (c : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    logScore (m:=m) (P:=P) (fun i => v i / c) p R = logScore v p R / c := by
  rw [logScore,logScore,sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem score_lower {P : ℚ} (m : ℕ) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, FeasibleCount n P →
      ∀ k : ℕ, 0 < k → k ≤ n^2 → ∀ v : Mobile m P → ℝ, 0 < scoreSize v →
      ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
        let p := uniformPair X
        Fintype.card X = n ∧ SwitchBudget k R S ∧ (k = 1 → OneSwitch R S) ∧
        ActiveLetters p R ∧ Paths.density p R = (P:ℝ) ∧
        c * scoreSize v * k / (n:ℝ)^2 ≤ |logScore v p R - logScore v p S| := by
  obtain ⟨w,b,h,z,l⟩ := uniform_tests m hp pl
  let c := b/4
  have t : 0 < c := by unfold c; positivity
  have j := eventually_all.mpr fun i => score_per_test m hp pl (h i) t
  refine ⟨c,t,?_⟩
  filter_upwards [j] with n a
  intro u k g f v x
  have q := score_normalize x
  obtain ⟨i,r⟩ := l _ q
  obtain ⟨X,_,_,R,S,y,o,h',e,p⟩ := a i u k g f _ q
    (by rwa [show 4*c = b by unfold c; ring])
  rw [score_div,score_div,← sub_div,abs_div,abs_of_pos x,le_div_iff₀ x] at p
  refine ⟨X,inferInstance,inferInstance,R,S,y,o,?_,h',e,(le_of_eq (by ring)).trans p⟩
  intro m
  subst k
  apply budget_one o
  rintro rfl
  have y' : (0:ℝ) < n := by rw [← y]; positivity
  rw [sub_self,abs_zero] at p
  exact (by positivity : 0 < c*(1:ℕ)/(n:ℝ)^2 * scoreSize v).not_ge p
end FormalResearch.Discrete.Paths.Fan
