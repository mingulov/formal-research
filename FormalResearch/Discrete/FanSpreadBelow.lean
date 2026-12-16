import FormalResearch.Discrete.FanSpreadShort

/-!
# All late cells can share one column below a subcritical density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ} {x : ℝ}

theorem spread_cutoff (nx : 1 < x) (kc : 1 ≤ K)
    (q : 0 < Q) (l : x*Q < 1) (M : ℕ) :
    ∃ N : ℕ, ∀ a ≥ N, ∀ b : ℕ, (b:ℝ) ≤ K*x^a →
      ∀ P : ℝ, 0 < P → P ≤ Q → 9*b*M*P^a ≤ P := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) l).const_mul (9*K*M*x)
  rw [mul_zero] at z
  obtain ⟨N,v⟩ := eventually_atTop.mp (z.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨N+1,?_⟩
  intro a na b w P hp g
  have nb : 1 ≤ a := by omega
  have t : 9*K*M*x*(x*Q)^(a-1) ≤ 1 := v (a-1) (by omega)
  have f : 9*(b:ℝ)*M*P^(a-1) ≤ 1 := by
    calc
      _ ≤ 9*(K*x^a)*M*Q^(a-1) := by gcongr
      _ = 9*K*M*x*(x*Q)^(a-1) := by
        rw [show x^a = x*x^(a-1) by rw [← pow_succ',Nat.sub_add_cancel nb],mul_pow]
        ring
      _ ≤ _ := t
  rw [show P^a = P^(a-1)*P by rw [← pow_succ,Nat.sub_add_cancel nb],← mul_assoc]
  exact mul_le_of_le_one_left hp.le f

theorem spread_below (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (m : 1 ≤ M)
    (w : 9*W.card*M*P^U.card ≤ P) :
    Spread A p R (exp 3) := by
  have b : 1 ≤ W.card := card_pos.mpr ⟨i,(cluster_shared r).2⟩
  obtain ⟨v,_,_,s,_,k,_⟩ := spread_hub hp e size b
  have u : P^U.card ≤ (p 0).p v :=
    le_of_mul_le_mul_left (w.trans k) (by positivity)
  refine spread_column r hp e (by positivity) le_rfl s (by simpa using u) ?_
  have t : (U.card:ℝ)+W.card+1 ≤ 3*W.card := by
    exact_mod_cast (show U.card+W.card+1 ≤ 3*W.card by have := r.size; omega)
  rw [mul_zero,add_zero,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact t

end FormalResearch.Discrete.Paths.Fan
