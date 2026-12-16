import FormalResearch.Discrete.FanSwitchRatio

/-!
# The quadratic scale for all switch budgets

For any fixed rational density below the cutoff and all large
feasible sizes the log-ratio is of order tk/n². At and above
the cutoff the ratio is one for every size.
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


omit [Fintype V] in
theorem budget_one (s : SwitchBudget 1 R R') (z : R ≠ R') : OneSwitch R R' := by
  cases s with
  | same => contradiction
  | step t v => cases t; exact v

theorem switch_lower {P : ℚ} (hd : 2 ≤ d) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1)
    (f : ¬FullMixed d P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, FeasibleCount n P →
      ∀ k : ℕ, 0 < k → k ≤ n^2 →
      ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
        let p := uniformPair X
        Fintype.card X = n ∧ SwitchBudget k R S ∧ (k = 1 → OneSwitch R S) ∧
        ActiveLetters p R ∧ Paths.density p R = (P:ℝ) ∧
        ∀ t : ℕ, exp (c*t*k/(n:ℝ)^2) ≤
          pointPrice (starCopies t d) p R / pointPrice (starCopies t d) p S := by
  obtain ⟨c,z,a⟩ := all_sizes_switch hd hp pl f
  refine ⟨c,z,?_⟩
  filter_upwards [a] with n b
  intro l k g j
  obtain ⟨X,_,_,R,S,u,h,y,e,w⟩ := b l k g j
  refine ⟨X,inferInstance,inferInstance,R,S,u,h,?_,y,e,?_⟩
  · intro r
    subst k
    apply budget_one h
    rintro rfl
    have q : (0:ℝ) < n := by rw [← u]; positivity
    rw [sub_self] at w
    exact (by positivity : 0 < c*(1:ℕ)/(n:ℝ)^2).not_ge w
  intro t
  rw [star_price_ratio hd hp pl e (h.margins.2.2.symm.trans e),exp_le_exp]
  exact (show c*t*k/(n:ℝ)^2 = t*(c*k/(n:ℝ)^2) by ring).trans_le
    (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _))

theorem switch_exact [Nonempty V] (hp : 0 < P) (pl : P < 1)
    (f : FullMixed d P) (e : Paths.density (uniformPair V) R = P)
    (s : SwitchBudget k R R') (t : ℕ) :
    let p := uniformPair V
    pointPrice (starCopies t d) p R = pointPrice (starCopies t d) p R' := by
  intro p
  obtain ⟨x,y,z⟩ := s.margins
  have e' := z.symm.trans e
  have h := exact_margin_factor hp pl f
  unfold pointPrice
  congr 1
  ext c
  change Atomic (starCopies t d) (fun _ => uniform V) R c ↔
    Atomic (starCopies t d) (fun _ => uniform V) R' c
  exact ⟨fun u => by simpa only [one_mul] using h V R' R e' e x.symm y.symm t c u,
    fun u => by simpa only [one_mul] using h V R R' e e' x y t c u⟩
end FormalResearch.Discrete.Paths.Fan
