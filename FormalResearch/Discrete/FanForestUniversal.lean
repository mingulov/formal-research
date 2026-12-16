import FormalResearch.Discrete.FanForestSparse

/-!
# A common polynomial optimization for the universal cap

Letting the density vary reduces every disjoint star forest to
a single polynomial minimum on the unit interval. The test only
needs binary OR relations, with both priors varying.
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


theorem full_atomic (D : Pattern 2 I E) (h : Paths.density p R = 1) : Atomic D p R 1 := by
  refine ⟨Paths.prior p,?_,fun T a => by rw [h,one_pow]⟩
  intro z hz e
  let y (j : Fin 2) := z j (D j e)
  have f : 0 < (block p).p y := prod_pos (s:=univ) fun j _ => block_support (block_support hz j) (D j e)
  by_contra v
  have g : (block p).mass (fun x => x = y) ≤ (block p).mass (fun x => ¬R x) :=
    Law.mass_le _ fun x t => t.symm ▸ v
  rw [Law.mass_single,mass_compl,show (block p).mass R = 1 from h,sub_self] at g
  exact f.not_ge g

theorem boundary_needed (g : DisjointStars D)
    (test : ∀ α β : Law Bool, 0 < Paths.density (sides α β) binary →
      Atomic D (sides α β) binary C) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ C * forestBoundary D q := by
  let f (i : I) := fun P => upperFactor (children D i).card P q
  have t : Tendsto (fun P => ∏ i, f i P) (𝓝[>] (0:ℝ)) (𝓝 (forestBoundary D q)) :=
    tendsto_finsetProd (f:=f) univ (fun _ _ => upper_zero _ q)
  apply ge_of_tendsto (t.const_mul C)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with P hp pl
  change 0 < P at hp
  change P < 1 at pl
  obtain ⟨α,β,e,h⟩ := forest_target g hp pl hq
  have a := test α β (by rwa [e])
  have n := forestValue_pos D hp pl hq
  have v := (inv_le_iff_one_le_mul₀ n).mp ((h C).mp a)
  refine v.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (cap_ge_one a)))
  exact prod_le_prod (fun _ _ => (orValue_pos _ hp pl hq.1 hq.2).le)
    (fun _ _ => (boundary_trap _ hp pl hq.1 hq.2).2)

theorem boundary_sufficient (g : DisjointStars D)
    (h : ∀ q ∈ Set.Icc (0:ℝ) 1, 1 ≤ C * forestBoundary D q) : Universal D C := by
  have one : 1 ≤ C := by
    have e : forestBoundary D 1 = 1 := by simp [forestBoundary,boundaryFactor]
    simpa only [e,mul_one] using h 1 ⟨zero_le_one,le_rfl⟩
  have c := zero_lt_one.trans_le one
  intro V _ p R hp
  rcases (Law.mass_one (block p) R).eq_or_lt with u|u
  · exact enlarge (full_atomic D u) one
  have y (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : C⁻¹ ≤ forestValue D (Paths.density p R) q := by
    refine ((inv_le_iff_one_le_mul₀' c).mpr (h _ hq)).trans ?_
    exact prod_le_prod (fun _ _ => (boundary_pos _ hq.1 hq.2).le)
      (fun _ _ => (boundary_trap _ hp u hq.1 hq.2).1)
  simpa only [inv_inv] using forest_sufficient g hp u (inv_pos.mpr c) y p R rfl

theorem forest_uniform_iff (g : DisjointStars D) :
    Universal D C ↔ ∀ q ∈ Set.Icc (0:ℝ) 1, 1 ≤ C * forestBoundary D q := by
  constructor
  · exact fun h _ hq => boundary_needed g (fun _ _ e => h _ _ e) hq
  exact boundary_sufficient g

theorem forest_uniform_exact (g : DisjointStars D) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, IsMinOn (forestBoundary D) (Set.Icc 0 1) q ∧
      ∀ C : ℝ, Universal D C ↔ (forestBoundary D q)⁻¹ ≤ C := by
  obtain ⟨q,hq,z⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (boundary_cont D).continuousOn
  have n : 0 < forestBoundary D q := prod_pos fun _ _ => boundary_pos _ hq.1 hq.2
  refine ⟨q,hq,z,?_⟩
  intro C
  rw [forest_uniform_iff g]
  constructor
  · exact fun h => (inv_le_iff_one_le_mul₀ n).mpr (h _ hq)
  intro k x hx
  exact ((inv_le_iff_one_le_mul₀ n).mp k).trans (mul_le_mul_of_nonneg_left
    (isMinOn_iff.mp z _ hx) ((inv_pos.mpr n).le.trans k))
end FormalResearch.Discrete.Paths.Fan
