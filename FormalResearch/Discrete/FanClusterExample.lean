import FormalResearch.Discrete.FanClusterProper

/-!
# Explicit examples with exactly d plus one active rows
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

abbrev ClusterSite (d m n : ℕ) := Option (Fin d) ⊕ Fin m ⊕ Fin n

def clusterJ (d m n : ℕ) : Finset (ClusterSite d m n) :=
  univ.image fun k => .inl (some k)

def clusterU (d m n : ℕ) : Finset (ClusterSite d m n) :=
  insert (.inl none) (univ.image fun k => .inr (.inl k))

def clusterW (d m n : ℕ) : Finset (ClusterSite d m n) :=
  insert (.inl none) (univ.image fun k => .inr (.inr k))

def clusterIndex (d m n : ℕ) (k : ClusterSite d m n) :=
  if k ∈ clusterJ d m n then clusterU d m n else
    if k = .inl none then clusterW d m n else ∅

abbrev ClusterEdge (d m n : ℕ) :=
  {e : ClusterSite d m n × ClusterSite d m n // e.1 ∈ clusterIndex d m n e.2}

def clusterPattern (d m n : ℕ) : Pattern 2 (ClusterSite d m n) (ClusterEdge d m n) :=
  sides (fun e => e.val.1) (fun e => e.val.2)

theorem cluster_rows (d m n : ℕ) (k : ClusterSite d m n) :
    parents (clusterPattern d m n) k = clusterIndex d m n k := by
  ext i
  rw [mem_row]
  constructor
  · rintro ⟨e,rfl,rfl⟩
    exact e.property
  exact fun h => ⟨⟨(i,k),h⟩,rfl,rfl⟩

theorem cluster_sizes (d m n : ℕ) :
    (clusterJ d m n).card = d ∧ (clusterU d m n).card = m+1 ∧
    (clusterW d m n).card = n+1 := by
  have a : Function.Injective (fun x : Fin d => (.inl (some x) : ClusterSite d m n)) := by
    intro x y h
    simpa only [Sum.inl.injEq,Option.some.injEq] using h
  have u : Function.Injective (fun x : Fin m => (.inr (.inl x) : ClusterSite d m n)) := by
    intro x y h
    simpa only [Sum.inr.injEq,Sum.inl.injEq] using h
  have v : Function.Injective (fun x : Fin n => (.inr (.inr x) : ClusterSite d m n)) := by
    intro x y h
    simpa only [Sum.inr.injEq] using h
  constructor
  · rw [clusterJ,card_image_of_injective _ a,card_univ,Fintype.card_fin]
  constructor
  · rw [clusterU,card_insert_of_notMem (by simp),card_image_of_injective _ u,
      card_univ,Fintype.card_fin]
  rw [clusterW,card_insert_of_notMem (by simp),card_image_of_injective _ v,
    card_univ,Fintype.card_fin]

theorem cluster_shape {m : ℕ} (hd : 1 ≤ d) (s : m ≤ n) :
    ClusterRows (clusterPattern d m n) (clusterU d m n) (clusterW d m n)
      (clusterJ d m n) (.inl none) (.inl none) := by
  obtain ⟨a,u,v⟩ := cluster_sizes d m n
  refine ⟨card_pos.mp (by omega),by simp [clusterJ],?_,by omega,cluster_rows d m n⟩
  ext i
  rcases i with i|i
  · simp [clusterU,clusterW]
  cases i <;> simp [clusterU,clusterW]

end FormalResearch.Discrete.Paths.Fan
