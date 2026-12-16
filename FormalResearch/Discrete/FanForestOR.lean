import FormalResearch.Discrete.FanForestBound

/-!
# The exact cost of each normalized binary target

The center-true row is never rejected. Every rejection therefore
selects the same normalized row degree in every component.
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


theorem atomic_forest_bound (g : DisjointStars D) (hp : 0 < P)
    (a : α₀.p true = universalShare P q) (b : β₀.p true = P*q)
    (e : Paths.density (sides α₀ β₀) binary = P) (h : Atomic D (sides α₀ β₀) binary C) :
    1 ≤ C * forestValue D P q := by
  obtain ⟨ν,ok,k⟩ := h
  have t (S : Finset I) : ReservedBound D S (sides α₀ β₀) P
      (C * ∏ i ∈ S, orValue (children D i).card P q) ν := by
    induction S using Finset.induction_on with
    | empty =>
      rw [prod_empty,mul_one]
      intro T _ x
      simpa only [e] using k T x
    | @insert i S n ih =>
      rw [prod_insert n,mul_comm (orValue _ _ _),← mul_assoc]
      exact reserved_insert g n hp a b ok ih
  have l := t univ (fun _ => ∅) (by intro i _ j; exact disjoint_empty_left _)
    (markVector I true)
  simpa [pin,Paths.price,Law.mass,Law.av_const,forestValue] using l

theorem floor_binary (d : ℕ) (hp : 0 < P) (pl : P < 1) (ql : q ≤ 1)
    (b : β₀.p true = P*q) (e : Paths.density (sides α₀ β₀) binary = P) :
    rowFloor (sides α₀ β₀) binary P d = orValue d P q := by
  rw [floor_rejected pl e]
  conv_rhs => rw [← (rejected pl e).av_const (orValue d P q)]
  apply Law.av_congr
  intro i hi
  cases i
  · have f : (sides α₀ β₀ 0).mass (fun y => hit binary y false) = P*q := by
      change β₀.mass (fun y => false = true ∨ y = true) = P*q
      simpa [Law.mass_single] using b
    rw [rowPoint,f,mul_div_cancel_left₀ _ hp.ne',min_eq_right ql]
  · have f : (sides α₀ β₀ 0).mass (fun y => hit binary y true) = 1 := by
      change β₀.mass (fun y => true = true ∨ y = true) = 1
      simp [Law.mass,Law.av_const]
    simp only [rejected,refusal,f,sub_self,zero_div,mul_zero,lt_self_iff_false] at hi

theorem forestValue_pos (D : Pattern 2 I E) (hp : 0 < P) (pl : P < 1)
    (h : q ∈ Set.Icc (0:ℝ) 1) : 0 < forestValue D P q :=
  prod_pos fun _ _ => orValue_pos _ hp pl h.1 h.2

theorem forest_binary_iff (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (a : α₀.p true = universalShare P q) (b : β₀.p true = P*q)
    (e : Paths.density (sides α₀ β₀) binary = P) :
    Atomic D (sides α₀ β₀) binary C ↔ (forestValue D P q)⁻¹ ≤ C := by
  constructor
  · exact fun h => (inv_le_iff_one_le_mul₀ (forestValue_pos _ hp pl hq)).mpr
      (atomic_forest_bound g hp a b e h)
  intro h
  apply enlarge _ h
  obtain ⟨ν,s,k⟩ := forest_paste g hp pl e univ
  refine ⟨ν,fun z hz u => s z hz u (mem_univ _),?_⟩
  intro T x
  simpa only [e,floor_binary _ hp pl hq.2 b e,prod_inv_distrib,forestValue] using k T x

theorem forest_target (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ α β : Law Bool, Paths.density (sides α β) binary = P ∧
      ∀ C : ℝ, Atomic D (sides α β) binary C ↔ (forestValue D P q)⁻¹ ≤ C := by
  obtain ⟨an,al,k⟩ := share_spec hp pl hq.1 hq.2
  let α := coin (universalShare P q) an al
  let β := coin (P*q) (mul_nonneg hp.le hq.1) ((mul_le_of_le_one_right hp.le hq.2).trans pl.le)
  have e : Paths.density (sides α β) binary = P := by
    rw [side_density,coin_density]
    exact k
  exact ⟨α,β,e,fun _ => forest_binary_iff g hp pl hq rfl rfl e⟩
end FormalResearch.Discrete.Paths.Fan
