import FormalResearch.Discrete.FanPermitPrice

/-!
# Charge only the slots whose projection is too narrow
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {H : Assignment 2 I V → Prop}

def permitDomain (μ : Law (Assignment 2 I V)) (H : Assignment 2 I V → Prop)
    (k : Fin 2) (i : I) (x : V) :=
  ∃ z, 0 < μ.p z ∧ H z ∧ z k i = x

theorem permit_fees (hp : 0 < P) (pay : permitPay A p P C μ) (n : 0 < μ.mass H) :
    ∃ f : Fin 2 → I → ℝ, (∀ k i, 1 ≤ f k i) ∧
      (∀ k i, P^(paths A k i) ≤ f k i * (p k).mass (permitDomain μ H k i)) ∧
      (∏ i, f 1 i) * (∏ i, f 0 i) * μ.mass H ≤ C := by
  let m k i := (p k).mass (permitDomain μ H k i)
  let w k i := P^(paths A k i)
  have cost (T : Scope 2 I) :
      P^(Paths.price (paths A) T) * μ.mass H ≤ C * ∏ k, ∏ i ∈ T k, m k i :=
    permit_price hp pay _ T fun z hz b k i _ => ⟨z,hz,b,rfl⟩
  have pos (k i) : 0 < m k i := by
    refine lt_of_le_of_ne (Law.mass_nonneg _ _) fun e => ?_
    have u := cost (fun _ => univ)
    have eq : (∏ k, ∏ i, m k i) = 0 := prod_eq_zero (mem_univ k)
      (prod_eq_zero (mem_univ i) e.symm)
    rw [eq,mul_zero] at u
    exact (mul_pos (pow_pos hp _) n).not_ge u
  let T (k : Fin 2) := univ.filter (fun i => m k i < w k i)
  let f k i := if i ∈ T k then w k i / m k i else 1
  refine ⟨f,?_,?_,?_⟩
  · intro k i
    by_cases u : i ∈ T k
    · rw [show f k i = w k i / m k i from if_pos u]
      exact (one_le_div (pos k i)).mpr (mem_filter.mp u).2.le
    · simp [f,u]
  · intro k i
    change w k i ≤ f k i * m k i
    by_cases u : i ∈ T k
    · simp only [f,u,↓reduceIte,div_mul_cancel₀ _ (pos k i).ne',le_refl]
    · simp only [f,u,↓reduceIte,one_mul]
      exact le_of_not_gt fun v => u (mem_filter.mpr ⟨mem_univ i,v⟩)
  have eq : (∏ i, f 1 i) * (∏ i, f 0 i) =
      P^(Paths.price (paths A) T) / (∏ k, ∏ i ∈ T k, m k i) := by
    rw [mul_comm,← Fin.prod_univ_two (fun k => ∏ i, f k i)]
    simp only [f,prod_ite_mem,univ_inter,w,prod_div_distrib,prod_pow_eq_pow_sum,Paths.price]
  rw [eq,div_mul_eq_mul_div]
  exact (div_le_iff₀ (prod_pos fun k _ => prod_pos fun i _ => pos k i)).mpr (cost T)

end FormalResearch.Discrete.Paths.Fan
