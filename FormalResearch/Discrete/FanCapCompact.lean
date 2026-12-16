import FormalResearch.Discrete.FanTensor

/-!
# Attainment for each finite instance

Compactness of the joint cap and law constraints. The proof does
not require strictly positive priors or a specific pattern.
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


def capRegion (D : Pattern 2 I E) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  {z : ℝ × (Assignment 2 I V → ℝ) | (∑ x, z.2 x) = 1 ∧
    (∀ x, ¬fits D R x → z.2 x ≤ 0) ∧
    ∀ T a, Paths.density p R ^ Paths.price (paths D) T *
      (∑ x, z.2 x * (if pin T a x then 1 else 0)) ≤
      z.1 * (Paths.prior p).mass (pin T a)}

theorem closed_region (D : Pattern 2 I E) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    IsClosed (capRegion D p R) := by
  unfold capRegion
  rw [Set.ofPred_and,Set.ofPred_and]
  refine (isClosed_eq (by fun_prop) continuous_const).inter (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    by_cases h : fits D R x
    · simp [h]
    simp only [h,not_false_eq_true,true_implies]
    exact isClosed_le (by fun_prop) continuous_const
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun T => ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)

theorem cap_region_iff (h : W ≤ C) :
    Atomic D p R W ↔ ∃ z ∈ Set.Icc (0 : ℝ × (Assignment 2 I V → ℝ)) (C,1) ∩ capRegion D p R,
      z.1 = W := by
  constructor
  · intro l
    have q := cap_ge_one l
    obtain ⟨ν,u,v⟩ := l
    refine ⟨(W,ν.p),⟨⟨⟨zero_le_one.trans q,ν.nn⟩,⟨h,?_⟩⟩,ν.total,?_,v⟩,rfl⟩
    · intro x
      exact (ν.mass_single x).symm.le.trans (ν.mass_one _)
    · exact fun x k => le_of_not_gt (fun b => k (u x b))
  rintro ⟨⟨c,m⟩,⟨⟨⟨_,n⟩,_⟩,a,u,v⟩,rfl⟩
  exact ⟨⟨m,n,a⟩,fun x b => by_contra (fun k => b.not_ge (u x k)),v⟩

theorem atomic_min (h : Atomic D p R C) : ∃ W, ∀ c, Atomic D p R c ↔ W ≤ c := by
  obtain ⟨z,a,_⟩ := (cap_region_iff (C:=C) le_rfl).mp h
  obtain ⟨x,b,u⟩ := (isCompact_Icc.inter_right (closed_region D p R)).exists_isMinOn
    ⟨z,a⟩ continuous_fst.continuousOn
  have t : x.1 ≤ C := b.1.2.1
  refine ⟨x.1,fun c => ⟨?_,enlarge ((cap_region_iff t).mpr ⟨x,b,rfl⟩)⟩⟩
  intro l
  rcases le_total C c with k|k
  · exact t.trans k
  obtain ⟨y,d,rfl⟩ := (cap_region_iff k).mp l
  exact u d
end FormalResearch.Discrete.Paths.Fan
