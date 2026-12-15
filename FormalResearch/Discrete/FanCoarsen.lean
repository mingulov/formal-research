import FormalResearch.Discrete.FanPrescribedBatch

/-!
# Coarsening the alphabet of a pointwise sampler

Mapping the letters separately in each part preserves every pin
constraint, without injectivity or any independence of the sampler.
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


variable {X : Type} [Fintype X] {m₀ : ℕ}

theorem coarse_density (p : Fin m₀ → Law V) (f : Fin m₀ → V → X)
    (R : (Fin m₀ → X) → Prop) :
    Paths.density p (fun z => R (act f z)) = Paths.density (fun j => (p j).map (f j)) R := by
  rw [Paths.density,Paths.density,block_map,Law.mass_map]

def coarse (I : Type) (f : Fin m₀ → V → X) : Assignment m₀ I V → Assignment m₀ I X :=
  fun z j i => f j (z j i)

theorem coarse_prior (I : Type) [Fintype I] [DecidableEq I]
    (p : Fin m₀ → Law V) (f : Fin m₀ → V → X) :
    (Paths.prior (I:=I) p).map (coarse I f) = Paths.prior (fun j => (p j).map (f j)) := by
  have e (j) : block (fun _ : I => (p j).map (f j)) =
      (block (fun _ : I => p j)).map (fun x i => f j (x i)) := by
    exact block_map (fun _ : I => p j) (fun _ => f j)
  unfold Paths.prior
  simp only [e]
  exact (block_map (fun j => block (fun _ : I => p j)) (fun j (x : I → V) i => f j (x i))).symm

theorem coarse_atomic {A : Pattern m₀ I E} (p : Fin m₀ → Law V) (f : Fin m₀ → V → X)
    (R : (Fin m₀ → X) → Prop) (h : Atomic A p (fun z => R (act f z)) C) :
    Atomic A (fun j => (p j).map (f j)) R C := by
  obtain ⟨ν,g,k⟩ := h
  refine ⟨ν.map (coarse I f),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := ν.preimage_pos _ y hy
    exact fun e => g x hx e
  intro T a
  rw [← coarse_density,← coarse_prior,Law.mass_map,Law.mass_map]
  apply event_compare ν (Paths.prior p) T (k T)
  intro x y g
  have e (j) (i) (hi : i ∈ T j) : coarse I f y j i = coarse I f x j i :=
    congrArg (f j) (g j i hi)
  exact ⟨fun u j i hi => (e j i hi).symm.trans (u j i hi),
    fun u j i hi => (e j i hi).trans (u j i hi)⟩
end FormalResearch.Discrete.Paths.Fan
