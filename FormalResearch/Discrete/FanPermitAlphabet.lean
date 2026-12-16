import FormalResearch.Discrete.FanPermitUpgrade

/-!
# A singly exponential price independent of both widths and multiplicity
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

omit [DecidableEq I] [Fintype V] in
theorem permit_repeated (r : Repeats A U J) (z z' : Assignment 2 I V) (q : fits A R z)
    (e : J.image (z 0) = J.image (z' 0)) (k l : I) (g : k ∈ U) (u : l ∈ J) :
    R (sides (z 1 k) (z' 0 l)) := by
  obtain ⟨w,hw,b⟩ := mem_image.mp
    (show z' 0 l ∈ J.image (z 0) by rw [e]; exact mem_image_of_mem _ u)
  rw [← b]
  exact repeated_valid r _ z q w hw k g

theorem permit_rectangle (r : Rectangle A U J) (hp : 0 < Paths.density p R)
    (s : Atomic A p R C) : Spread A p R (2^Fintype.card V * C) := by
  have u : Repeats A U J := fun k hk => by rw [r.2.2,if_pos hk]
  have t : Permit A p R (Finset V) C := by
    refine permit_token s (fun z => J.image (z 0)) ?_
    intro z z' q _ e k l g
    rw [r.2.2] at g
    split at g
    · exact permit_repeated u z z' q e k l g ‹l ∈ J›
    exact (notMem_empty _ g).elim
  simpa [Fintype.card_finset] using permit_upgrade hp t

theorem permit_cluster (r : ClusterRows A U W J i j) (hp : 0 < Paths.density p R)
    (s : Atomic A p R C) :
    Spread A p R ((2^Fintype.card V * (Fintype.card V : ℝ)) * C) := by
  have t : Permit A p R (Finset V × V) C := by
    refine permit_token s (fun z => (J.image (z 0),z 0 j)) ?_
    intro z z' q _ e k l g
    rw [r.rows] at g
    split_ifs at g with u v
    · exact permit_repeated (cluster_repeats r) z z' q (Prod.mk.inj e).1 k l g u
    · subst l
      rw [← scan_parents] at q
      rw [← (Prod.mk.inj e).2]
      exact q k j (by rwa [r.rows,if_neg u,if_pos rfl])
    exact (notMem_empty _ g).elim
  simpa [Fintype.card_prod,Fintype.card_finset] using permit_upgrade hp t

end FormalResearch.Discrete.Paths.Fan
