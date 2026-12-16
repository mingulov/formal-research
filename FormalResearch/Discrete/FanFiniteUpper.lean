import FormalResearch.Discrete.FanFiniteSlope

/-!
# Uniform sampler from either of the two finite alphabet rate tests
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x η : ℝ}

def finitePrice (d : ℕ) (t x K η : ℝ) :=
  max (128*(2*finiteBill d t x K)) (clusterPrice d x K η)

def FiniteRate (d : ℕ) (t x η P : ℝ) :=
  (P*x)^d*t^(d-1) ≤ 1 ∨ x^d*(P*(1-P)^(d-1)+((d-1:ℕ):ℝ)*η) ≤ 1

theorem finite_rate_lift (nx : 1 < x) (hp : 0 < P) (pl : P ≤ 1)
    (nh : 0 ≤ h) (lh : h ≤ 1) (n : 0 < η) (y : h+P ≤ 1+η)
    (s : x^d*(P*(1-P)^(d-1)+((d-1:ℕ):ℝ)*η) ≤ 1) :
    P*h^(d-1)*x^d ≤ 1 := by
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (d-1)) n.le
  have e := overlap_lipschitz (sub_nonneg.mpr pl) nh lh b
    (t:=d-1) (mul_le_mul_of_nonneg_left (by linarith only [y]) (Nat.cast_nonneg _))
  rw [mul_comm]
  apply le_trans _ s
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left e hp.le,mul_le_of_le_one_left b pl]

theorem finite_upper (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (ht : 1 ≤ t) (nx : 1 < x) (kc : 1 ≤ K) (bnd : (W.card:ℝ) ≤ K*x^U.card)
    (n : 0 < η) (le : η ≤ 1/8) (hp : 0 < P) (z : FiniteRate J.card t x η P) :
    FiniteAt A (3*finiteSize t U.card) P (finitePrice J.card t x K η) := by
  intro V _ l p R e
  by_cases da : J.card ≤ U.card
  · rcases le_total (1+η) ((p 1).mass (clusterZone p R P W.card) + P) with h|h
    · exact enlarge (cluster_large r hd hp e n le h)
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    rcases z with a|a
    · exact enlarge (finite_compact r hp e ht nx kc bnd l a
        (by linarith only [h,le])) (le_max_left _ _)
    have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
    have s := finite_rate_lift nx hp pl ((p 1).mass_nonneg _) ((p 1).mass_one _) n h a
    exact enlarge (finite_sparse r hd da hp e nx kc bnd le s h)
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have g : W.card ≤ ⌈K*x^J.card⌉₊ := by
    have a : (W.card:ℝ) ≤ (⌈K*x^J.card⌉₊:ℝ) := (bnd.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nx.le (by omega))
        (zero_le_one.trans kc))).trans (Nat.le_ceil _)
    exact_mod_cast a
  have b (k : I) : (parents A k).card ≤ ⌈K*x^J.card⌉₊ := by
    rw [r.rows]
    split_ifs
    · exact r.size.trans g
    · exact g
    exact Nat.zero_le _
  exact enlarge (region_upper b (cluster_core r) p R (e.symm ▸ hp))
    ((le_max_left _ _).trans (le_max_right _ _))

end FormalResearch.Discrete.Paths.Fan
