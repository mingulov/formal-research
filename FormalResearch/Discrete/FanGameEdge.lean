import FormalResearch.Discrete.FanGameMacro

/-!
# A two-letter lower certificate for arbitrary correlated laws
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

/-- The two exposed letters are those at the shared earlier site and
the later hub. Their degrees determine the only fees raised to powers
that grow with the long width and the number of copies. -/
def gameEdge (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ)
    (a b d : ℕ) (C : ℝ) :=
  ∃ (x y : V) (z w u t : ℝ), R (sides x y) ∧
    1 ≤ z ∧ 1 ≤ w ∧ 1 ≤ u ∧ 1 ≤ t ∧
    P ≤ z*(p 1).p x ∧ P ≤ w*brushCol R (p 1) y ∧
    P^a ≤ u*brushRow R (p 0) x ∧ P^b ≤ t*(p 0).p y ∧
    (w^(b-1)*z)*(u^d*t) ≤ C

theorem game_edge (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) (v : Atomic A p R C) :
    gameEdge p R P U.card W.card J.card ((Fintype.card V:ℝ)^2*C) := by
  obtain ⟨μ,g,pay⟩ := v
  rw [e] at pay
  let F (v : V × V) (z : Assignment 2 I V) := z 1 i = v.1 ∧ z 0 j = v.2
  obtain ⟨⟨x,y⟩,n,d⟩ := permit_heavy μ F (fun z _ => ⟨(z 1 i,z 0 j),rfl,rfl⟩)
  rw [Fintype.card_prod,Nat.cast_mul,← sq] at d
  obtain ⟨f,b,h,c⟩ := permit_fees hp pay n
  have m : (∏ k, f 1 k)*(∏ k, f 0 k) ≤ (Fintype.card V:ℝ)^2*C := by
    have nn : 0 ≤ (∏ k, f 1 k)*(∏ k, f 0 k) :=
      mul_nonneg (prod_nonneg fun k _ => zero_le_one.trans (b 1 k))
        (prod_nonneg fun k _ => zero_le_one.trans (b 0 k))
    linarith only [mul_le_mul_of_nonneg_left d nn,
      mul_le_mul_of_nonneg_left c (sq_nonneg (Fintype.card V:ℝ))]
  obtain ⟨ui,wi⟩ := cluster_shared r
  have t : parents A j = W := by rw [r.rows,if_neg r.separate,if_pos rfl]
  have sc (z) (hz : 0 < μ.p z) : scan (parents A) R z := by
    rw [scan_parents]
    exact g z hz
  have right (k) (hk : k ∈ W) :
      P ≤ f 1 k*brushCol R (p 1) y := by
    have u := h 1 k
    rw [active_price (show k ∈ parents A j by rwa [t]),pow_one] at u
    refine u.trans (mul_le_mul_of_nonneg_left
      ((p 1).mass_le (B:=fun a => R (sides a y)) ?_) (zero_le_one.trans (b 1 k)))
    rintro _ ⟨z,hz,s,rfl⟩
    rw [← show z 0 j = y from s.2]
    exact sc z hz k j (by rwa [t])
  have left (k) (hk : k ∈ J) :
      P^U.card ≤ f 0 k*brushRow R (p 0) x := by
    have u := h 0 k
    rw [later_price,cluster_repeats r k hk] at u
    refine u.trans (mul_le_mul_of_nonneg_left
      ((p 0).mass_le (B:=fun a => R (sides x a)) ?_) (zero_le_one.trans (b 0 k)))
    rintro _ ⟨z,hz,s,rfl⟩
    rw [← show z 1 i = x from s.1]
    exact repeated_valid (cluster_repeats r) _ z (g z hz) k hk i ui
  obtain ⟨w,nw,cw,zw⟩ := permit_best ⟨i,wi⟩ (b 1) _ right
  obtain ⟨u,nu,cu,zu⟩ := permit_best r.nonempty (b 0) _ left
  refine ⟨x,y,f 1 i,w,u,f 0 j,?_,b 1 i,nw,nu,b 0 j,?_,cw,cu,?_,?_⟩
  · by_contra no
    have v : μ.mass (F (x,y)) ≤ μ.mass (fun _ => False) := by
      apply permit_mass
      intro z hz s
      apply no
      rw [← show z 1 i = x from s.1,← show z 0 j = y from s.2]
      exact sc z hz i j (by rwa [t])
    rw [μ.mass_empty (fun _ h => h)] at v
    exact n.not_ge v
  · have v := h 1 i
    rw [active_price (show i ∈ parents A j by rwa [t]),pow_one] at v
    rw [← Law.mass_single]
    refine v.trans (mul_le_mul_of_nonneg_left ((p 1).mass_le ?_) (zero_le_one.trans (b 1 i)))
    rintro _ ⟨z,_,s,rfl⟩
    exact s.1
  · have v := h 0 j
    rw [later_price,t] at v
    rw [← Law.mass_single]
    refine v.trans (mul_le_mul_of_nonneg_left ((p 0).mass_le ?_) (zero_le_one.trans (b 0 j)))
    rintro _ ⟨z,_,s,rfl⟩
    exact s.2
  have x' := permit_left_bill r (b 1) (fun k _ => b 1 k) zw le_rfl le_rfl nw (b 1 i)
  rw [one_pow,one_mul] at x'
  exact le_trans (mul_le_mul x' (permit_right_bill r (b 0) zu le_rfl nu (b 0 j))
    (mul_nonneg (pow_nonneg (zero_le_one.trans nu) _) (zero_le_one.trans (b 0 j)))
    (prod_nonneg fun k _ => zero_le_one.trans (b 1 k))) m

end FormalResearch.Discrete.Paths.Fan
