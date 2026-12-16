import FormalResearch.Discrete.FanTollSide

/-!
# Weighted versus uniform thresholds on a prescribed alphabet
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

def tollSquare (a M : ℕ) :=
  ∃ C : ℝ, ∀ {V : Type} [Fintype V] [Nonempty V], Fintype.card V ≤ M →
    ∀ R, Paths.density (gamePrior V) R = 1/2 →
      ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b →
        Atomic (clusterPattern d (a-1) b) (gamePrior V) R C

theorem toll_square (v : 1 ≤ a) : tollSquare a M ↔ M < tollSide a := by
  constructor
  · rintro ⟨C,g⟩
    by_contra! u
    obtain ⟨m,p,w,f⟩ := toll_first v
    have l : 0 < m := p
    have i : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have b : cutBounded (2*m) (2*m*m) a := by
      refine ⟨C,?_⟩
      intro V _ _ n R e
      exact g (by omega) R (by rw [cut_density,e,n,← toll_area p])
    have h := (cut_bounded_iff (by omega) i (by nlinarith) v).mp b
    exact Bool.noConfusion (h.symm.trans f)
  intro h
  refine ⟨(M:ℝ)^(a+1),?_⟩
  intro V _ _ size R e d b l t
  obtain ⟨m,p,w,f⟩ := toll_even e
  have pp : 0 < m := p
  have i : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have z : cutScan (2*m) (2*m*m) a = false := by
    by_contra! q
    have u := toll_minimal p v (Bool.eq_true_of_not_eq_false q)
    omega
  apply spread_atomic
  exact spread_enlarge (cut_success z v i w f (cluster_shape l t)
    ((cluster_sizes d (a-1) b).2.1.trans (Nat.sub_add_cancel v)))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show 2*m ≤ M by omega)) _)

/-- The threshold is attained and can force exponential loss even
for correlated samples; both orders and area are exact. -/
theorem toll_square_rate (v : 1 ≤ a) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V), Fintype.card V = tollSide a ∧
      ∃ (R : (Fin 2 → V) → Prop) (K : ℝ), Paths.density (gamePrior V) R = 1/2 ∧
        1 < K ∧ ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b → ∀ C : ℝ,
        Atomic (clusterPattern d (a-1) b) (gamePrior V) R C →
          K^min d b ≤ (tollSide a:ℝ)^2*C := by
  obtain ⟨m,p,w,f⟩ := toll_first v
  have pp : 0 < m := p
  have i : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨V,j,n,size,R,K,e,r,z⟩ := cut_exponential (by omega) i (by nlinarith) v f
  rw [w]
  exact ⟨V,j,n,size,R,K,by rw [cut_density,e,size,← toll_area p],r,z⟩

end FormalResearch.Discrete.Paths.Fan
