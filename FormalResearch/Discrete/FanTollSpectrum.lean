import FormalResearch.Discrete.FanTollSkipped

/-!
# Exact uniform half-density spectrum at every order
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

/-- The order is now prescribed exactly, rather than capped. Both
priors are uniform, on the same n letters. -/
def tollAt (a n : ℕ) :=
  ∃ C : ℝ, ∀ {V : Type} [Fintype V] [Nonempty V], Fintype.card V = n →
    ∀ R, Paths.density (gamePrior V) R = 1/2 →
      ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b →
        Atomic (clusterPattern d (a-1) b) (gamePrior V) R C

def tollBad (a n : ℕ) := 2 ∣ n ∧ tollSide a ≤ n ∧ ¬ tollSkipped a n

theorem toll_spectrum_good [Nonempty V] (r : ClusterRows A U W J i j)
    (v : 1 ≤ a) (d : U.card = a) (n' : Fintype.card V = n)
    (e : Paths.density (gamePrior V) R = 1/2) (g : ¬ tollBad a n) :
    Spread A (gamePrior V) R ((n:ℝ)^(a+1)) := by
  obtain ⟨m,p,w,f⟩ := toll_even e
  have pp : 0 < m := p
  have ne : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  subst n
  rw [w] at g ⊢
  have h : cutScan (2*m) (2*m*m) a = false := by
    by_contra! q
    exact g ⟨dvd_mul_right _ _,(toll_windows p v).mp (Bool.eq_true_of_not_eq_false q)⟩
  exact cut_success h v ne w f r d

theorem toll_spectrum_loss (v : 1 ≤ a) (u : tollBad a n) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V), Fintype.card V = n ∧
      ∃ (R : (Fin 2 → V) → Prop) (K : ℝ), Paths.density (gamePrior V) R = 1/2 ∧
        1 < K ∧ ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b → ∀ C : ℝ,
        Atomic (clusterPattern d (a-1) b) (gamePrior V) R C →
          K^min d b ≤ (n:ℝ)^2*C := by
  obtain ⟨⟨m,rfl⟩,h,b⟩ := u
  obtain ⟨_,_,f,_⟩ := toll_first v
  have p : 1 ≤ m := by omega
  have pp : 0 < m := p
  have ne : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨V,j,z,size,R,K,e,r,w⟩ := cut_exponential (by omega) ne (by nlinarith) v
    ((toll_windows p v).mpr ⟨h,b⟩)
  exact ⟨V,j,z,size,R,K,by rw [cut_density,e,size,← toll_area p],r,w⟩

theorem toll_spectrum (v : 1 ≤ a) : tollAt a n ↔ ¬ tollBad a n := by
  constructor
  · rintro ⟨C,g⟩ u
    obtain ⟨V,j,z,size,R,K,e,k,w⟩ := toll_spectrum_loss v u
    obtain ⟨d,h⟩ := pow_unbounded_of_one_lt ((n:ℝ)^2*C) k
    let b := a+d
    have p : 1 ≤ b := by unfold b;omega
    have l : a-1 ≤ b := by unfold b;omega
    have t := w b b p l C (g size R e b b p l)
    rw [min_self] at t
    exact h.not_ge ((pow_le_pow_right₀ k.le (show d ≤ b by unfold b;omega)).trans t)
  intro g
  refine ⟨(n:ℝ)^(a+1),?_⟩
  intro V _ _ size R e d b p l
  exact spread_atomic (toll_spectrum_good (cluster_shape p l) v
    ((cluster_sizes d (a-1) b).2.1.trans (Nat.sub_add_cancel v)) size e g)

end FormalResearch.Discrete.Paths.Fan
