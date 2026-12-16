import FormalResearch.Discrete.FanOverlapOne

/-!
# Realizing both sides of the threshold by a single added incidence
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

abbrev HingeSite (m n : ℕ) := Bool ⊕ Fin m ⊕ Fin n

def hingeLeft (m n : ℕ) : Finset (HingeSite m n) :=
  insert (.inl false) (univ.image fun v => .inr (.inl v))

def hingeRight (m n : ℕ) : Finset (HingeSite m n) :=
  insert (.inl false) (univ.image fun v => .inr (.inr v))

def hingeAt (m n : ℕ) (i : HingeSite m n) :=
  if i = .inl false then hingeLeft m n else if i = .inl true then hingeRight m n else ∅

abbrev HingeEdge (m n : ℕ) := {e : HingeSite m n × HingeSite m n // e.1 ∈ hingeAt m n e.2}

def hinge (m n : ℕ) : Pattern 2 (HingeSite m n) (HingeEdge m n) :=
  sides (fun e => e.val.1) (fun e => e.val.2)

def hingeBridge (m n : ℕ) : HingeEdge m n :=
  ⟨(.inl false,.inl true),by simp [hingeAt,hingeRight]⟩

def unhinge (m n : ℕ) :
    Pattern 2 (HingeSite m n) {e : HingeEdge m n // e ≠ hingeBridge m n} :=
  fun k e => hinge m n k e.val

theorem hinge_rows (m n : ℕ) (k : HingeSite m n) :
    parents (hinge m n) k = hingeAt m n k := by
  ext i
  rw [mem_row]
  constructor
  · rintro ⟨e,rfl,rfl⟩
    exact e.property
  exact fun h => ⟨⟨(i,k),h⟩,rfl,rfl⟩

theorem hinge_size (m n : ℕ) :
    (hingeLeft m n).card = m+1 ∧ (hingeRight m n).card = n+1 ∧
      hingeLeft m n ∩ hingeRight m n = {.inl false} := by
  have u : Function.Injective (fun v : Fin m => (.inr (.inl v) : HingeSite m n)) := by
    intro x y h
    simpa only [Sum.inr.injEq,Sum.inl.injEq] using h
  have v : Function.Injective (fun v : Fin n => (.inr (.inr v) : HingeSite m n)) := by
    intro x y h
    simpa only [Sum.inr.injEq] using h
  constructor
  · rw [hingeLeft,card_insert_of_notMem (by simp),card_image_of_injective _ u,
      card_univ,Fintype.card_fin]
  constructor
  · rw [hingeRight,card_insert_of_notMem (by simp),card_image_of_injective _ v,
      card_univ,Fintype.card_fin]
  ext x
  rcases x with (_|_)|x
  · simp [hingeLeft,hingeRight]
  · simp [hingeLeft,hingeRight]
  cases x <;> simp [hingeLeft,hingeRight]

theorem unhinge_unit (m n : ℕ) : Universal (unhinge m n) 1 := by
  intro V _ p R hp
  refine unit_law ?_ p R hp
  intro e f h
  change e.val.val.1 = f.val.val.1 at h
  change e.val.val.2 = f.val.val.2
  have side (w : {e : HingeEdge m n // e ≠ hingeBridge m n}) :
      w.val.val.2 = .inl false ∧ w.val.val.1 ∈ hingeLeft m n ∨
      w.val.val.2 = .inl true ∧ w.val.val.1 ∈ hingeRight m n ∧ w.val.val.1 ≠ .inl false := by
    have a := w.val.property
    unfold hingeAt at a
    split_ifs at a with u v
    · exact Or.inl ⟨u,a⟩
    · exact Or.inr ⟨v,a,fun q => w.property (Subtype.ext (Prod.ext q v))⟩
    exact (notMem_empty _ a).elim
  rcases side e with ⟨u,a⟩|⟨u,a,c⟩ <;> rcases side f with ⟨v,b⟩|⟨v,b,d⟩
  · exact u.trans v.symm
  · rw [h] at a
    have g := mem_inter.mpr ⟨a,b⟩
    rw [(hinge_size m n).2.2,mem_singleton] at g
    exact (d g).elim
  · rw [← h] at b
    have g := mem_inter.mpr ⟨b,a⟩
    rw [(hinge_size m n).2.2,mem_singleton] at g
    exact (c g).elim
  exact u.trans v.symm

end FormalResearch.Discrete.Paths.Fan
