import FormalResearch.Discrete.FanDichotomyPolynomial

/-!
# A simultaneous product sampler with separate coordinate prices
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {F G : I → V → Prop} {f g : I → ℝ} {w : I → ℕ} {q : Law V}

def spreadDraw (q : Law V) (F : I → V → Prop) :=
  block fun k => restrictLaw q (F k)

/-- Only product draws, obtained by restricting each coordinate of
the original prior to a nonnull set chosen before seeing any draws. -/
def Spread (A : Pattern 2 I E) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (C : ℝ) :=
  ∃ F G : I → V → Prop, (∀ k, 0 < (p 1).mass (F k)) ∧ (∀ k, 0 < (p 0).mass (G k)) ∧
    let ν := joint (spreadDraw (p 1) F) (fun _ => spreadDraw (p 0) G)
    (∀ z, 0 < ν.p z → fits A R z) ∧
      ∀ T a, (Paths.density p R)^(Paths.price (paths A) T) * ν.mass (pin T a) ≤
        C * (Paths.prior p).mass (pin T a)

def SpreadAt (A : Pattern 2 I E) (N : ℕ) (P C : ℝ) :=
  ∀ {V : Type} [Fintype V], Fintype.card V ≤ N →
    ∀ (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop), Paths.density p R = P → Spread A p R C

def SpreadAll (A : Pattern 2 I E) (N : ℕ) (C : ℝ) :=
  ∀ {P : ℝ}, 0 < P → SpreadAt A N P C

theorem spread_atomic (v : Spread A p R C) : Atomic A p R C := by
  obtain ⟨F,G,_,_,u,w⟩ := v
  exact ⟨_,u,w⟩

theorem spread_enlarge (v : Spread A p R C) (t : C ≤ D) : Spread A p R D := by
  obtain ⟨F,G,n,m,u,w⟩ := v
  exact ⟨F,G,n,m,u,fun T a => (w T a).trans (mul_le_mul_of_nonneg_right t (Law.mass_nonneg _ _))⟩

omit [Fintype I] [DecidableEq I] in
theorem spread_positive (hp : 0 < P) (nf : ∀ k, 1 ≤ f k)
    (cap : ∀ k, P^(w k) ≤ f k*q.mass (F k)) (k : I) : 0 < q.mass (F k) :=
  pos_of_mul_pos_right ((pow_pos hp _).trans_le (cap k)) (zero_le_one.trans (nf k))

theorem spread_cap (hp : 0 < P) (nf : ∀ k, 1 ≤ f k)
    (cap : ∀ k, P^(w k) ≤ f k*q.mass (F k)) (s : Finset I) (a : I → V) :
    P^(∑ k ∈ s, w k)*(spreadDraw q F).mass (onSet s a) ≤
      (∏ k, f k)*∏ k ∈ s, q.p (a k) := by
  rw [spreadDraw,onSet_prob,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  have h : (∏ k ∈ s, f k) ≤ ∏ k, f k :=
    prod_le_prod_of_subset_of_one_le (subset_univ _)
      (fun k _ => zero_le_one.trans (nf k)) (fun k _ _ => nf k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => q.nn _))
  rw [← prod_mul_distrib]
  apply prod_le_prod (fun k _ => mul_nonneg (pow_nonneg hp.le _) (Law.nn _ _))
  intro k _
  refine (mul_le_mul_of_nonneg_right (cap k) (Law.nn _ _)).trans ?_
  rw [mul_assoc,mul_comm (q.mass _)]
  exact mul_le_mul_of_nonneg_left (restrict_bound (spread_positive hp nf cap k) _)
    (zero_le_one.trans (nf k))

theorem spread_product (hp : 0 < P) (e : Paths.density p R = P)
    (nf : ∀ k, 1 ≤ f k) (ng : ∀ k, 1 ≤ g k)
    (u : ∀ k, P^(paths A 1 k) ≤ f k*(p 1).mass (F k))
    (v : ∀ k, P^(paths A 0 k) ≤ g k*(p 0).mass (G k))
    (valid : ∀ k l, k ∈ parents A l → ∀ x y, 0 < (p 1).p x → 0 < (p 0).p y →
      F k x → G l y → R (sides x y)) :
    Spread A p R ((∏ k, f k)*(∏ k, g k)) := by
  let μ := spreadDraw (p 1) F
  let ν := fun _ : I → V => spreadDraw (p 0) G
  refine ⟨F,G,spread_positive hp nf u,spread_positive hp ng v,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := (draw μ ν).preimage_pos (fun w => sides w.1 w.2) z hz
    obtain ⟨a,b⟩ := draw_pos.mp h
    rw [← scan_parents]
    intro k l t
    have i := (restrict_pos (spread_positive hp nf u k) (x k)).mp (block_support a k)
    have j := (restrict_pos (spread_positive hp ng v l) (y l)).mp (block_support b l)
    exact valid k l t _ _ i.1 j.1 i.2 j.2
  intro T a
  rw [e]
  exact joint_cap μ ν p (paths A) hp (prod_nonneg fun k _ => zero_le_one.trans (ng k))
    (spread_cap hp nf u) (fun _ _ => spread_cap hp ng v) T a

end FormalResearch.Discrete.Paths.Fan
