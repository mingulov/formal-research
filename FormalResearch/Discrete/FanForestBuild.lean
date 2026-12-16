import FormalResearch.Discrete.FanForestSplit

/-!
# Pasting the variable-degree star samplers

All components use the same relation and the same two letter laws.
A separate cost is only paid once for each active earlier vertex.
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


theorem in_branch (g : DisjointStars D) (i : I) (e : E) (j : Fin 2) :
    D j e ∈ branchSet D i j ↔ D 1 e = i := by
  fin_cases j
  · change D 0 e ∈ children D i ↔ D 1 e = i
    rw [child_iff,one_parent g (edge_child D e),mem_singleton,eq_comm]
  · exact mem_singleton

theorem paste_from {price : I → ℝ} (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P)
    (localPlan : ∀ i, Atomic (crop D (children D i)) p R (price i)) (S : Finset I) :
    ∃ μ : Law (Assignment 2 I V),
      (∀ z, 0 < μ.p z → ∀ u, D 1 u ∈ S → R (fun j => z j (D j u))) ∧
      ∀ T a, P^Paths.price (paths D) T * μ.mass (pin T a) ≤
        (∏ i ∈ S, price i) * (Paths.prior p).mass (pin T a) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Paths.prior p,by simp,?_⟩
    intro T a
    rw [prod_empty,one_mul]
    exact mul_le_of_le_one_left (Law.mass_nonneg _ _) (pow_le_one₀ hp.le pl.le)
  | @insert i S hi ih =>
    obtain ⟨μ,a,b⟩ := ih
    obtain ⟨ν,c,d⟩ := localPlan i
    let B := branchSet D i
    refine ⟨glue B μ ν,?_,?_⟩
    · intro z hz
      obtain ⟨⟨x,y⟩,h,rfl⟩ := (μ.independent ν).preimage_pos (fun z => cut B z.1 z.2) z hz
      obtain ⟨hx,hy⟩ := (strict_mul (μ.nn x) (ν.nn y)).mp h
      intro u hu
      rcases mem_insert.mp hu with w|w
      · have f : (fun j => cut B x y j (D j u)) = (fun j => y j (D j u)) :=
          funext fun j => if_pos ((in_branch g i u j).mpr w)
        rw [f]
        exact c y hy ⟨u,(in_branch g i u 0).mpr w⟩
      have ne : D 1 u ≠ i := fun z => hi (z ▸ w)
      have f : (fun j => cut B x y j (D j u)) = (fun j => x j (D j u)) :=
        funext fun j => if_neg (mt (in_branch g i u j).mp ne)
      rw [f]
      exact a x hx u w
    intro T z
    rw [prod_insert hi,mul_comm (price i)]
    have q := d (innerPart T B) z
    rw [e] at q
    exact glue_cost p T B z (w:=paths D) (u:=paths D)
      (fun _ _ => le_rfl) (prices_crop _ _) hp pl.le (b _ _) q

theorem forest_paste (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (S : Finset I) :
    ∃ μ : Law (Assignment 2 I V),
      (∀ z, 0 < μ.p z → ∀ u, D 1 u ∈ S → R (fun j => z j (D j u))) ∧
      ∀ T a, P^Paths.price (paths D) T * μ.mass (pin T a) ≤
        (∏ i ∈ S, (rowFloor p R P (children D i).card)⁻¹) * (Paths.prior p).mass (pin T a) := by
  exact paste_from g hp pl e (each_star g hp pl e) S

theorem forest_sufficient (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (wp : 0 < W) (h : ∀ q ∈ Set.Icc (0:ℝ) 1, W ≤ forestValue D P q) :
    AtDensity D P W⁻¹ := by
  intro V _ p R e
  obtain ⟨μ,a,b⟩ := forest_paste g hp pl e univ
  refine ⟨μ,fun z hz u => a z hz u (mem_univ _),?_⟩
  intro T x
  rw [e]
  refine (b T x).trans (mul_le_mul_of_nonneg_right ?_ (Law.mass_nonneg _ _))
  rw [prod_inv_distrib]
  simpa only [one_div] using one_div_le_one_div_of_le wp (forest_floor hp pl e wp h)
end FormalResearch.Discrete.Paths.Fan
