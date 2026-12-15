import FormalResearch.Discrete.FanHalfPrice

/-!
# Bisection equivalence for a prescribed earlier law

The threshold is attained exactly at a half-mass subset.
This tests equality, not just approximation of the optimum.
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


theorem half_subset (r : Rectangle D {i} J) (d : J.card = 2) {S : Finset V}
    (k : subsetLaw w S < 3/5) :
    subsetPrice D w (3/5) S ≤ 27/25 ∧
      (subsetPrice D w (3/5) S = 27/25 ↔ subsetLaw w S = 1/2) := by
  let a := subsetLaw w S
  let q := remainingPoint (3/5) a
  obtain ⟨v,u,_⟩ := remaining_spec (by norm_num : (0:ℝ) < 3/5) (by norm_num)
    (show 0 ≤ a from Law.mass_nonneg _ _) k
  obtain ⟨n,t⟩ := half_cost v.1 v.2
  have b : q = 1/3 ↔ a = 1/2 := by
    constructor
    · intro h
      change universalShare (3/5) q = a at u
      rw [h] at u
      norm_num [universalShare] at u
      exact u.symm
    · intro h
      unfold q
      rw [h]; norm_num [remainingPoint]
  rw [subsetPrice,(single_star_forest r).2,d,show (27:ℝ)/25 = (25/27:ℝ)⁻¹ by norm_num,
    inv_inj,t,b]
  exact ⟨one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 25/27) n |>
    (by simpa only [one_div] using ·),Iff.rfl⟩

theorem fixed_earlier_partition [Nontrivial V] (w : Law V)
    (r : Rectangle D {i} J) (d : J.card = 2) :
    FixedEarlier D w (3/5) (27/25) ∧
    ((∀ C : ℝ, FixedEarlier D w (3/5) C → 27/25 ≤ C) ↔
      ∃ S : Finset V, subsetLaw w S = 1/2) := by
  have g := (single_star_forest r).1
  have b := fixed_earlier_iff (w:=w) (C:=27/25) g
    (by norm_num : (0:ℝ) < 3/5) (by norm_num)
  refine ⟨b.mpr (fun _ k => (half_subset r d k).1),?_⟩
  constructor
  · intro h
    obtain ⟨S,k,_,f,_⟩ := fixed_earlier_exact w g (by norm_num : (0:ℝ) < 3/5) (by norm_num)
    obtain ⟨n,t⟩ := half_subset r d k
    exact ⟨S,t.mp (le_antisymm n (h _ ((f _).mpr le_rfl)))⟩
  · rintro ⟨S,s⟩ C c
    have k : subsetLaw w S < 3/5 := by rw [s]; norm_num
    have v := (fixed_earlier_iff g (by norm_num) (by norm_num)).mp c S k
    rwa [(half_subset r d k).2.mpr s] at v

theorem partition_fork [Nontrivial V] (w : Law V) :
    IsLeast {C : ℝ | FixedEarlier (biclique 1 2) w (3/5) C} (27/25) ↔
      ∃ S : Finset V, subsetLaw w S = 1/2 := by
  obtain ⟨U,J,r,h,d⟩ := biclique_spec (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  obtain ⟨n,t⟩ := fixed_earlier_partition w r d
  exact ⟨fun g => t.mp (fun _ c => g.2 c),fun k => ⟨n,fun _ c => t.mpr k _ c⟩⟩
end FormalResearch.Discrete.Paths.Fan
