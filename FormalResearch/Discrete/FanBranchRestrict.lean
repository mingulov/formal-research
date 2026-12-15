import FormalResearch.Discrete.FanShapeSwitch

/-!
# Restricting to one component

A law on the whole assignment can be tested locally by using only
branch pins. Refill the other coordinates from the reference law.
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


theorem branch_price (g : DisjointStars D) (h : (children D i).Nonempty)
    (k : ∀ j, K j ⊆ branchSet D i j) :
    Paths.price (paths (crop D (children D i))) K = Paths.price (paths D) K := by
  have r := branch_rect g h
  refine sum_congr rfl fun j _ => sum_congr rfl fun x hx => ?_
  have t := k j hx
  fin_cases j
  · have u : x ∈ children D i := t
    change paths (crop D (children D i)) 0 x = paths D 0 x
    rw [later_price,later_price,r.2.2,if_pos u,one_parent g u]
  have u : x ∈ ({i} : Finset I) := t
  obtain ⟨y,hy⟩ := h
  have b : x ∈ parents (crop D (children D i)) y := by
    rwa [r.2.2,if_pos hy]
  have a : x ∈ parents D y := by rwa [one_parent g hy]
  change paths (crop D (children D i)) 1 x = paths D 1 x
  rw [active_price a,active_price b]

theorem branch_restrict (g : DisjointStars D) (h : (children D i).Nonempty)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (u : ∀ z, 0 < ν.p z → fits D R z)
    (v : ∀ K, (∀ j, K j ⊆ branchSet D i j) → ∀ y,
      P^Paths.price (paths D) K * ν.mass (pin K y) ≤ C * (Paths.prior p).mass (pin K y)) :
    Atomic (crop D (children D i)) p R C := by
  let B := branchSet D i
  let μ : Law (Assignment 2 I V) := Paths.prior p
  refine ⟨glue B μ ν,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,y⟩,q,rfl⟩ := (μ.independent ν).preimage_pos (fun z => cut B z.1 z.2) z hz
    have a := u y ((strict_mul (μ.nn x) (ν.nn y)).mp q).2
    intro w
    have t := (in_branch g i w.val 0).mp w.property
    have b : (fun j => cut B x y j (crop D (children D i) j w)) =
        (fun j => y j (D j w.val)) :=
      funext fun j => if_pos ((in_branch g i w.val j).mpr t)
    rw [b]
    exact a w.val
  intro T x
  rw [e]
  apply glue_cap p T B x (w:=paths (crop D (children D i))) (v:=paths (crop D (children D i)))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) hp pl.le
  · rw [one_mul]
    exact mul_le_of_le_one_left (Law.mass_nonneg _ _) (pow_le_one₀ hp.le pl.le)
  · have k : ∀ j, innerPart T B j ⊆ branchSet D i j := fun _ => inter_subset_right
    rw [branch_price g h k]
    exact v _ k _
end FormalResearch.Discrete.Paths.Fan
