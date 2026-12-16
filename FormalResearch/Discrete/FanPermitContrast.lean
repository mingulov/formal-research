import FormalResearch.Discrete.FanPermitArbitrary

/-!
# A correlation boundary even at fixed multiplicity
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

/-- For equal widths and any fixed d ≥ 2, arbitrary sampling has one
factor even without an alphabet cap. Independence has one factor
if and only if the alphabet caps are bounded, on any subsequence. -/
theorem permit_contrast {ι : Type} (hd : 2 ≤ d) (m N : ι → ℕ) :
    (∃ C : ℝ, ∀ k, Universal (clusterPattern d (m k) (m k)) C) ∧
    ((∃ C : ℝ, ∀ k, SpreadAll (clusterPattern d (m k) (m k)) (N k) C) ↔
      ∃ M : ℕ, ∀ k, N k ≤ M) := by
  obtain ⟨x,n,e⟩ := cluster_critical (by omega : 2 ≤ d+1)
  have k : 1 ≤ 1+(x-1)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr n.le))
  obtain ⟨C,t⟩ := cluster_sufficient hd n k
    (cluster_smaller hd (Nat.lt_succ_self d) n e.le)
  have r (i : ι) := cluster_shape (by omega : 1 ≤ d) (le_refl (m i))
  have a (i : ι) : Universal (clusterPattern d (m i) (m i)) C := by
    obtain ⟨_,_,b⟩ := cluster_width n (m i)
    obtain ⟨len,u,w⟩ := cluster_sizes d (m i) (m i)
    refine t _ _ _ _ _ _ (r i) len ?_
    rw [u,w,Nat.cast_add,Nat.cast_one]
    have s : (m i:ℝ) ≤ clusterWidth x (m i) := by exact_mod_cast (cluster_width n (m i)).1
    exact (add_le_add_left s _).trans b
  refine ⟨⟨C,a⟩,?_,?_⟩
  · rintro ⟨_,v⟩
    exact permit_cap_required (copies:=fun _ => d) (m:=m) (n:=m)
      (fun _ => by omega) (fun _ => le_rfl) v
  rintro ⟨M,g⟩
  refine (spread_finite_independent (copies:=fun _ => d) (m:=m) (n:=m)
    (fun _ => by omega) (fun _ => le_rfl) g).mp ⟨C,?_⟩
  intro i P hp V _ _ p R h
  exact a i p R (h ▸ hp)

end FormalResearch.Discrete.Paths.Fan
