import FormalResearch.Discrete.FanPrescribedForest

/-!
# The exact finite subset formula

Here the earlier law is kept fixed. The later law and relation are
adversarial. One worst relation and one two-letter later law witness
the sharp bound simultaneously against every proposed cap.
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


theorem prescribed_max (D : Pattern 2 I E) (w : Law V) (hp : 0 < P) :
    ∃ S : Finset V, subsetLaw w S < P ∧ ∀ T : Finset V, subsetLaw w T < P →
      subsetPrice D w P T ≤ subsetPrice D w P S := by
  let L := univ.filter (fun S : Finset V => subsetLaw w S < P)
  have f : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [subsetLaw,Law.mass,Law.av_const,hp]⟩⟩
  obtain ⟨S,h,m⟩ := L.exists_max_image (subsetPrice D w P) f
  exact ⟨S,(mem_filter.mp h).2,fun T k => m T (mem_filter.mpr ⟨mem_univ _,k⟩)⟩

theorem fixed_earlier_exact [Nontrivial V] (w : Law V) (g : DisjointStars D)
    (hp : 0 < P) (pl : P < 1) :
    ∃ S : Finset V, subsetLaw w S < P ∧
      (∀ T : Finset V, subsetLaw w T < P → subsetPrice D w P T ≤ subsetPrice D w P S) ∧
      (∀ C : ℝ, FixedEarlier D w P C ↔ subsetPrice D w P S ≤ C) ∧
      ∃ β : Law V, ∃ t s : V, (∀ i, 0 < β.p i → i = t ∨ i = s) ∧
        Paths.density (sides w β) (subsetOR S t) = P ∧ ∀ C : ℝ,
        Atomic D (sides w β) (subsetOR S t) C ↔ subsetPrice D w P S ≤ C := by
  obtain ⟨S,k,m⟩ := prescribed_max D w hp
  have b (C : ℝ) : FixedEarlier D w P C ↔ subsetPrice D w P S ≤ C := by
    rw [fixed_earlier_iff g hp pl]
    exact ⟨fun f => f _ k,fun v T t => (m T t).trans v⟩
  obtain ⟨β,t,s,n,e,u⟩ := prescribed_witness g hp pl k
  exact ⟨S,k,m,b,β,t,s,n,e,fun C => ⟨u C,fun h => (b C).mpr h _ _ e⟩⟩

theorem prescribed_test_iff [Nontrivial V] (g : DisjointStars D) (hp : 0 < P) (pl : P < 1) :
    FixedEarlier D w P C ↔ ∀ (β : Law V) (S : Finset V) (t s : V),
      (∀ i, 0 < β.p i → i = t ∨ i = s) →
      Paths.density (sides w β) (subsetOR S t) = P → Atomic D (sides w β) (subsetOR S t) C := by
  refine ⟨fun h _ _ _ _ _ e => h _ _ e,?_⟩
  intro h
  obtain ⟨S,_,_,b,β,t,s,n,e,u⟩ := fixed_earlier_exact w g hp pl
  exact (b C).mpr ((u C).mp (h β S t s n e))
end FormalResearch.Discrete.Paths.Fan
