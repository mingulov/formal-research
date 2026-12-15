import FormalResearch.Discrete.FanTestTable

/-!
# Swapping a visible and an unused coordinate

Matching one side requires that the index of the other side
not be the chosen unused coordinate. The single matching
handles every observed row or column at once.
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

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


theorem unused_label (a : I) (S : Finset (TestLetter I)) (s : S.card ≤ k)
    (h : k+1 < Fintype.card I) :
    ∃ t, a ≠ t ∧ ∀ x ∈ S, indexLabel a x ≠ t := by
  have x : (insert a (S.image (indexLabel a))).card < (univ : Finset I).card := by
    rw [card_univ]
    exact (card_insert_le _ _).trans_lt ((Nat.succ_le_succ (card_image_le.trans s)).trans_lt h)
  obtain ⟨t,_,y⟩ := exists_mem_notMem_of_card_lt_card x
  exact ⟨t,fun z => y (mem_insert.mpr (Or.inl z.symm)),fun x u z =>
    y (mem_insert_of_mem (z ▸ mem_image_of_mem (indexLabel a) u))⟩

theorem bit_plus_one (x : ZMod 2) : x+1=1 ↔ x=0 :=
  ⟨fun h => add_right_cancel (h.trans (zero_add _).symm),fun h => by rw [h,zero_add]⟩

theorem swap_row {a b t : I} (l : a ≠ t) (x y : TestLetter I) (h : indexLabel a x ≠ t) :
    twoTable a b 0 x y ↔ twoTable a b 1 x (swapTag a t y) := by
  rcases y with y|⟨j,y⟩
  · rcases x with x|⟨i,x⟩ <;> rfl
  rcases x with x|⟨i,x⟩
  · simp [twoTable,swapTag,plainRow,inCommon,cluster]
  change i ≠ t at h
  by_cases z : j = a
  · subst j
    by_cases q : i = a
    · subst i
      simp only [twoTable,tagRow,swapTag,inTrade,true_or,if_true,and_self,flip_visible y l,
        ← add_assoc,bit_plus_one]
    simp [twoTable,tagRow,swapTag,inTrade,q,flip_hidden y q h]
  simp [twoTable,tagRow,swapTag,z]

theorem swap_column {a b t : I} (l : a ≠ t) (x y : TestLetter I) (h : indexLabel a y ≠ t) :
    twoTable a b 0 x y ↔ twoTable a b 1 (swapTag a t x) y := by
  rcases x with x|⟨i,x⟩
  · rfl
  rcases y with y|⟨j,y⟩
  · rfl
  change j ≠ t at h
  by_cases z : i = a
  · subst i
    by_cases q : j = a
    · subst j
      simp only [twoTable,tagRow,swapTag,inTrade,true_or,if_true,and_self,flip_visible x l,
        add_right_comm (x.val a) 1,bit_plus_one]
    simp [twoTable,tagRow,swapTag,q,flip_hidden x q h]
  simp [twoTable,tagRow,swapTag,z]
end FormalResearch.Discrete.Paths.Fan
