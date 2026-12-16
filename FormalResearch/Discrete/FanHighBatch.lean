import FormalResearch.Discrete.FanRowMatrix

/-!
# Adding up all high-row credits

The discount equals the total redraw rate times the fraction
of pinned leaves and the share of compatible low rows.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


def degrees (β : Law V) (G : V → V → Prop) (i : V) := β.mass (G i)

theorem high_batch (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (bl : ∀ i, 0 < θ.p i → degrees β G i < P)
    (hs : ∀ i, h i = 0 ∨ (0 < h i ∧ P ≤ degrees β G i)) :
    ∃ σ : V → Law (I → V), GoodBatch J G h σ ∧ ∀ S ⊆ J, ∀ x,
      (∀ i, h i * leafCost P (σ i) S x ≤ h i * leafPrior β S x) ∧
      (∑ i, h i * leafCost P (σ i) S x) ≤
        ((∑ i, h i) - compatible θ G S x * ((S.card:ℝ)/J.card) *
          rateSum h (degrees β G) J.card P) * leafPrior β S x := by
  have t (i : V) : ∃ u : Law (I → V), (0 < h i → GoodRow J (G i) u) ∧
      ∀ S ⊆ J, ∀ x, h i * leafCost P u S x ≤
        (h i - compatible θ G S x * ((S.card:ℝ)/J.card) *
          (h i * redrawRate J.card P (degrees β G i))) * leafPrior β S x := by
    rcases hs i with e|⟨g,c⟩
    · exact ⟨iid I β,by simp [e]⟩
    obtain ⟨u,v,k⟩ := pooled_credit (β:=β) (G:=G) (H:=G i) hd hp pl bl c
    refine ⟨u,fun _ => v,fun S j x => (mul_le_mul_of_nonneg_left (k S j x) g.le).trans ?_⟩
    unfold degrees
    exact le_of_eq (by ring)
  choose σ good cost using t
  refine ⟨σ,fun i => ⟨(hs i).elim Eq.ge (fun v => v.1.le),good i⟩,?_⟩
  intro S g x
  constructor
  · intro i
    refine (cost i S g x).trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (mul_nonneg (mul_nonneg (Law.mass_nonneg _ _) (by positivity)) ?_))
        (leaf_nonneg _ _ _))
    rcases hs i with e|⟨y,c⟩
    · simp [e]
    exact mul_nonneg y.le (redraw_rate hp pl c (Law.mass_one _ _) _).1
  · have u := sum_le_sum (s:=univ) (fun i _ => cost i S g x)
    rw [← sum_mul,sum_sub_distrib,← mul_sum] at u
    exact u

theorem all_high (hp : 0 < P) (ha : P ≤ highMass w (degrees β G) P)
    (J : Finset I) : Prepaid β G J P 1 w.p := by
  let a := highMass w (degrees β G) P
  let h := highWeight w (degrees β G) P
  let H (i : V) := P/a*h i
  let σ (i : V) := iid I (restrictLaw β (G i))
  have p := hp.trans_le ha
  have t : ∑ i, H i = P := by unfold H; rw [← mul_sum]; exact div_mul_cancel₀ _ p.ne'
  have r (i : V) : (0 ≤ H i ∧ (0 < H i → GoodRow J (G i) (σ i))) ∧
      H i ≤ w.p i ∧ ∀ S : Finset I, ∀ x, H i * leafCost P (σ i) S x ≤ H i*leafPrior β S x := by
    unfold H h highWeight
    split
    next v =>
      obtain ⟨u,c⟩ := direct_row (β:=β) (H:=G i) hp v J
      have n := mul_nonneg (div_nonneg hp.le p.le) (w.nn i)
      exact ⟨⟨n,fun _ => u⟩,mul_le_of_le_one_left (w.nn i) ((div_le_one p).mpr ha),
        fun S x => mul_le_mul_of_nonneg_left (c S x) n⟩
    next => simp [w.nn]
  refine matrix_prepaid hp (h:=H) (l:=0) (σ:=σ) (ρ:=σ) (fun i => (r i).1)
    (by intro i; simp) (by simp [t]) ?_
  intro S _ x
  simp only [Pi.zero_apply,zero_mul,add_zero]
  refine ⟨fun i => ((r i).2.2 S x).trans
    (mul_le_mul_of_nonneg_right (r i).2.1 (leaf_nonneg _ _ _)),?_⟩
  have s := sum_le_sum (s:=univ) (fun i _ => (r i).2.2 S x)
  rwa [← sum_mul,t] at s
end FormalResearch.Discrete.Paths.Fan
