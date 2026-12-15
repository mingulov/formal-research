import FormalResearch.Discrete.FanProductVariation

/-!
# Finite first variation with a prescribed mean

The support alphabet is fixed, including a zero state. No
attainment assertion on an infinite space of probability measures
is required.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


def BestOn (w : Law V) (f : V → ℝ) (G : (I → V) → ℝ) :=
  ∀ v : Law V, v.av f = w.av f → (iid I v).av G ≤ (iid I w).av G

theorem finite_best (w : Law V) (f : V → ℝ) (G : (I → V) → ℝ) :
    ∃ v : Law V, v.av f = w.av f ∧ BestOn v f G ∧ (iid I w).av G ≤ (iid I v).av G := by
  let S := Set.Icc (0 : V → ℝ) 1 ∩ {u : V → ℝ | ∑ i, u i = 1} ∩
    {u : V → ℝ | ∑ i, u i*f i = w.av f}
  have c : IsCompact S := by
    refine (isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)).inter_right
      (isClosed_eq ?_ continuous_const) <;> fun_prop
  have inside (v : Law V) (h : v.av f = w.av f) : v.p ∈ S := by
    refine ⟨⟨⟨v.nn,fun i => ?_⟩,v.total⟩,h⟩
    exact (single_le_sum (s:=univ) (f:=v.p) (fun j _ => v.nn j) (mem_univ i)).trans_eq v.total
  have k : Continuous (fun u : V → ℝ => rawValue u G) := by
    unfold rawValue
    fun_prop
  obtain ⟨u,hu,g⟩ := c.exists_isMaxOn ⟨_,inside w rfl⟩ k.continuousOn
  let v : Law V := ⟨u,hu.1.1.1,hu.1.2⟩
  have b : v.av f = w.av f := hu.2
  exact ⟨v,b,fun t h => g (inside t (h.trans b)),g (inside w rfl)⟩

theorem variation_nonpositive {G : (I → V) → ℝ} (best : BestOn w f G)
    (D : V → ℝ) (n : ∑ i, D i = 0) (e : ∑ i, D i*f i = 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ w.p i+t*D i) :
    ∑ i, D i*coordinateResponse w G i ≤ 0 := by
  apply le_of_tendsto (product_variation w G D).tendsto_slope_zero_right
  filter_upwards [h,self_mem_nhdsWithin] with t a b
  let v : Law V := ⟨fun i => w.p i+t*D i,a,by rw [sum_add_distrib,← mul_sum,n,w.total]; ring⟩
  have q : v.av f = w.av f := by
    simp only [Law.av,v,add_mul,mul_assoc,sum_add_distrib,← mul_sum,e,mul_zero,add_zero]
  have z : 0 < t := b
  simp only [zero_add,zero_mul,add_zero,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (best v q))

end FormalResearch.Discrete.Paths.Fan
