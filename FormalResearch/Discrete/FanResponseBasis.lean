import FormalResearch.Discrete.FanResponseSwitch

/-!
# A fixed basis of admissible switch measurements

For every feasible large size and every budget, a single
set of pairs witnesses stable sensitivity of every signed
score. No smaller collection gives the real-score estimate.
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


variable {v q₀ : Mobile m P → ℝ} {M₀ : Finset (Mobile m P → ℝ)}


theorem switch_row_lower {P : ℚ} (m : ℕ) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, FeasibleCount n P →
      ∀ k : ℕ, 0 < k → k ≤ n^2 → ∀ v : Mobile m P → ℝ, 0 < scoreSize v →
        ∃ u, LegalRow n k u ∧ c * scoreSize v ≤ |readout v u| := by
  obtain ⟨c,z,a⟩ := score_lower m hp pl
  refine ⟨c,z,?_⟩
  filter_upwards [a] with n b
  intro l k g j v h
  obtain ⟨X,_,_,R,S,t,u,i,y,e,w⟩ := b l k g j v h
  refine ⟨_,⟨X,inferInstance,inferInstance,R,S,t,u,i,y,e,rfl⟩,?_⟩
  rw [readout_abs,t,le_div_iff₀ (by positivity)]
  have p : (0:ℝ) < n := by rw [← t]; positivity
  exact (div_le_iff₀ (by positivity)).mp w

theorem switch_basis {P : ℚ} (m : ℕ) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop, FeasibleCount n P →
      ∀ k : ℕ, 0 < k → k ≤ n^2 →
      ∃ T : Finset (Mobile m P → ℝ), T.card = (mobileSet m P).card ∧
        (∀ u ∈ T, LegalRow n k u) ∧
        ∀ v, A*scoreSize v ≤ measurements T v ∧ measurements T v ≤ B*scoreSize v := by
  obtain ⟨c,z,a⟩ := switch_row_lower m hp pl
  let b := 2*scoreRate m P
  have t : 0 ≤ b := mul_nonneg (by norm_num) (scoreRate_nn m hp)
  let N := Fintype.card (Mobile m P)
  let K := selectionCost c b N
  have y : 0 < K := selection_pos z t N
  refine ⟨K⁻¹,(N:ℝ)*b+1,by positivity,by positivity,?_⟩
  filter_upwards [a] with n h
  intro e k x j
  have r := fun r (q : LegalRow (P:=P) (m:=m) n k r) => switch_row_upper hp pl x q
  obtain ⟨T,f,g,l⟩ := stable_rows z t (h e k x j) r
  refine ⟨T,by rw [f,Fintype.card_coe],g,fun v => ⟨(inv_mul_le_iff₀ y).mpr (l v),?_⟩⟩
  have p : measurements T v ≤ ∑ _ ∈ T, b*scoreSize v := sum_le_sum fun u q => r u (g u q) v
  rw [sum_const,nsmul_eq_mul,f] at p
  linarith only [p,scoreSize_nn v,show Fintype.card (Mobile m P) = N from rfl]
end FormalResearch.Discrete.Paths.Fan
