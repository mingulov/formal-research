import FormalResearch.Discrete.FanClusterRare

/-!
# A sharp necessary exponential rate at one fixed density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {ε : ℝ}

theorem cluster_load (r : Repeats A U J) (len : J.card = d) (hd : 2 ≤ d)
    (hj : parents A j = W) (hi : i ∈ U) (hw : i ∈ W)
    (hp : 0 < P) (pl : P ≤ 1/2) (g : AtDensity A P C)
    (hh : h = 1-P+δ*P) (ph : 0 < h) (hl : h ≤ 1)
    (n : 0 < δ) (l : δ ≤ 1/16) (c : C*δ ≤ 1/8)
    (nq : 0 < Q) (lq : Q < 1) (ne : 0 < ε) (le : ε ≤ δ)
    (v : (Q*(1+ε))^d ≤ P*h^(d-1)) :
    (W.card:ℝ)*Q^U.card ≤ 2*C/(δ*ε) := by
  obtain ⟨β,D,L,eq,b,s,w,u,m,f,o,t,y,z,k⟩ :=
    cluster_pressure hp pl hh n l nq lq ne le U.card
  have e := cluster_test r (card_pos.mp (by omega)) hj hi hw hp g f ph hl o b s w u t
  rw [len,z] at e
  have a := cluster_rare hd hp ph nq n l v w m U.card
  rw [← eq] at a
  have cp := zero_le_one.trans (at_least_one g hp (by linarith))
  have j : 1 ≤ 2*C*(1-β*ε)^W.card := by
    linarith only [c,e,mul_le_mul_of_nonneg_left y cp,mul_le_mul_of_nonneg_left a cp]
  have p := mul_nonneg b ne.le
  have q := mul_le_mul_of_nonneg_left j (show 0 ≤ 1+(W.card:ℝ)*(β*ε) by positivity)
  rw [le_div_iff₀ (by positivity)]
  have z' := mul_le_mul_of_nonneg_left (overlap_decay p k W.card) cp
  rw [eq] at q z'
  linarith only [q,z']

/-- Any ambient pattern must pass the repeated-row scale test. It
suffices to assume a common factor at the single density 1/d. -/
theorem cluster_necessary (hd : 2 ≤ d) (C : ℝ) :
    ∃ x K : ℝ, 1 < x ∧ x^d*clusterBound d < 1 ∧ 1 ≤ K ∧
    ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I),
      AtDensity A (1/d) C → Repeats A U J → J.card = d → parents A j = W →
      i ∈ U → i ∈ W → (W.card:ℝ) ≤ K*x^U.card := by
  obtain ⟨hp,pl⟩ := cluster_density_pos hd
  obtain ⟨n,l,c,_⟩ := overlap_margin C
  obtain ⟨h,Q,ε,hh,ph,hl,nq,lq,w,ne,le,v⟩ := cluster_margin hd hp pl n l
  refine ⟨Q⁻¹,max 1 (2*C/(overlapMargin C*ε)),(one_lt_inv₀ nq).mpr lq,?_,le_max_left _ _,?_⟩
  · rw [inv_pow,mul_comm,← div_eq_mul_inv,div_lt_one (pow_pos nq _)]
    exact w
  intro I E _ _ A U W J i j g r len hj hi hw
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos nq _)]
  exact (cluster_load r len hd hj hi hw hp pl g hh ph hl n l c nq lq ne le v).trans
    (le_max_right _ _)

end FormalResearch.Discrete.Paths.Fan
