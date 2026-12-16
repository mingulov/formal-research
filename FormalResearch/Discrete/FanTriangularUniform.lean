import FormalResearch.Discrete.FanTriangularBasis

/-!
# A uniform separation constant

Compactness of the coefficient sphere makes the lower estimate
independent of the choice and signs of all coefficients.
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


theorem probe_uniform (w : Mobile m P → ProbeLaw)
    (h : ∀ i, TriTest i.val P (w i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Mobile m P → ℝ, scoreSize v = 1 →
      ∃ i, c ≤ |testScore v (w i)| := by
  let S := {v : Mobile m P → ℝ | scoreSize v = 1}
  let f := fun v : Mobile m P → ℝ => ∑ i, |testScore v (w i)|
  have j : Continuous f := continuous_finsetSum _ (fun i _ => (testScore_cts (w i)).abs)
  by_cases u : S.Nonempty
  · obtain ⟨v,k,l⟩ := scoreSize_compact.exists_isMinOn u j.continuousOn
    obtain ⟨i,t⟩ := probe_separation w h (show 0 < scoreSize v by
      exact zero_lt_one.trans_eq (show scoreSize v = 1 from k).symm)
    have p : 0 < f v := sum_pos' (fun _ _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr t⟩
    let N := Fintype.card (Mobile m P)
    have n : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    refine ⟨f v/N,div_pos p n,?_⟩
    intro x hx
    have a : ∑ _ : Mobile m P, f v/(N:ℝ) ≤ ∑ j, |testScore x (w j)| := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ n.ne']
      exact l (show x ∈ S from hx)
    obtain ⟨j,_,r⟩ := exists_le_of_sum_le (univ_nonempty_iff.mpr ⟨i⟩) a
    exact ⟨j,r⟩
  exact ⟨1,zero_lt_one,fun v hv => False.elim (u ⟨v,hv⟩)⟩

theorem uniform_tests (m : ℕ) (hp : 0 < P) (pl : P < 1) :
    ∃ (w : Mobile m P → ProbeLaw) (c : ℝ), (∀ i, TriTest i.val P (w i)) ∧ 0 < c ∧
      ∀ v : Mobile m P → ℝ, scoreSize v = 1 → ∃ i, c ≤ |testScore v (w i)| := by
  choose w h using fun i : Mobile m P => triangular_test (mobile_spec i).2.1 hp pl (mobile_spec i).2.2
  obtain ⟨c,l,r⟩ := probe_uniform w h
  exact ⟨w,c,h,l,r⟩
end FormalResearch.Discrete.Paths.Fan
