import FormalResearch.Discrete.FanFlipAmplification

/-!
# Retained mass of a fixed instance, in arbitrary arity

Use zero as the floor, without requiring an attainment theorem
or a nonempty pattern for the perturbation inequality.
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


def inverseOffers (A : Pattern r I E) (w : Fin r → Law V) (G : (Fin r → V) → Prop) : Set ℝ :=
  {z | z = 0 ∨ (0 < z ∧ Atomic A w G z⁻¹)}

def instanceRetention (A : Pattern r I E) (w : Fin r → Law V) (G : (Fin r → V) → Prop) :=
  sSup (inverseOffers A w G)

theorem inverse_offer_le {m : ℝ} (g : m ∈ inverseOffers A w G) : m ≤ 1 := by
  rcases g with h|⟨n,μ,_,f⟩
  · exact h.trans_le zero_le_one
  obtain ⟨x,_⟩ := μ.exists_pos
  exact (one_le_inv₀ n).mp (by simpa [pin,Paths.price,Law.mass,Law.av_const] using f (fun _ => ∅) x)

theorem inverse_price_bound (A : Pattern r I E) (w : Fin r → Law V) (G : (Fin r → V) → Prop) :
    0 ≤ instanceRetention A w G ∧ instanceRetention A w G ≤ 1 := by
  have z : 0 ∈ inverseOffers A w G := Or.inl rfl
  exact ⟨le_csSup ⟨1,fun _ h => inverse_offer_le h⟩ z,
    csSup_le ⟨0,z⟩ (fun _ h => inverse_offer_le h)⟩

theorem inverse_feasible (n : 0 < W) (g : Atomic A w G W⁻¹) : W ≤ instanceRetention A w G :=
  le_csSup ⟨1,fun _ h => inverse_offer_le h⟩ (show W ∈ inverseOffers A w G from Or.inr ⟨n,g⟩)

def AcceptsBudget (A : Pattern r I E) (w : Fin r → Law V)
    (P W : ℝ) (σ : Law (Assignment r I V)) :=
  ∀ T a, P ^ Paths.price (paths A) T * σ.mass (pin T a) ≤
    W⁻¹ * (Paths.prior w).mass (pin T a)

theorem retain_fits (h : 0 < W) (e : Paths.density w G' = P)
    (g : AcceptsBudget A w P W σ) : W * σ.mass (fits A G') ≤ instanceRetention A w G' := by
  rcases (σ.mass_nonneg (fits A G')).eq_or_lt with k|k
  · rw [← k,mul_zero]
    exact (inverse_price_bound _ _ _).1
  apply inverse_feasible (mul_pos h k)
  refine ⟨restrictLaw σ (fits A G'),fun x hx => ((restrict_pos k x).mp hx).2,?_⟩
  intro T x
  rw [e,mul_inv,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ k,mul_assoc,
    mul_comm _ (σ.mass _),restrict_mass σ k]
  exact (mul_le_mul_of_nonneg_left (σ.mass_le (fun _ a => a.2))
    (pow_nonneg (e ▸ Law.mass_nonneg _ _) _)).trans (g T x)
end FormalResearch.Discrete.Paths.Fan
