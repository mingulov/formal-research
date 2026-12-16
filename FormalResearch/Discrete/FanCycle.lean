import FormalResearch.Discrete.FanFork

/-!
# One connected cycle and a fixed two-letter target

Follow X(j,false), Y(j,false), X(j,true), Y(j,true),
X(j+1,false) modulo t. Both sides have 2t vertices.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

abbrev Site (t : ℕ) := Fin t × Bool
abbrev Arc (t : ℕ) := Site t × Bool

variable [NeZero t]

def nextSite (i : Site t) : Site t :=
  if i.2 then (i.1+1,false) else (i.1,true)

def ringPattern (t : ℕ) [NeZero t] : Pattern 2 (Site t) (Arc t) :=
  sides (fun e => if e.2 then nextSite e.1 else e.1) Prod.fst

theorem next_ne (i : Site t) : nextSite i ≠ i := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [nextSite]

theorem ring_parents (i : Site t) : parents (ringPattern t) i = {i,nextSite i} := by
  ext x
  rw [mem_row,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨j,b⟩,h,rfl⟩
    change j = i at h
    subst j
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨(x,false),rfl,rfl⟩
    · exact ⟨(i,true),rfl,rfl⟩

theorem ring_costs (i : Site t) :
    paths (ringPattern t) 1 i = 1 ∧ paths (ringPattern t) 0 i = 2 := by
  rw [earlier_price,if_pos ⟨(i,false),rfl⟩,later_price,ring_parents]
  simp [(next_ne i).symm]

def ring_packing (t : ℕ) [NeZero t] : Packing (ringPattern t) t 2 where
  root i := (i,true)
  tip := id
  roots _ _ h := congrArg Prod.fst h
  tips := Function.injective_id
  touch i b := by
    cases b
    · exact ⟨((i,false),true),rfl,rfl⟩
    · exact ⟨((i,true),false),rfl,rfl⟩
  first i := (ring_costs _).1
  bound i := (ring_costs _).2.le

theorem cycle_cost {C : ℝ} (h : Atomic (ringPattern t) (sides rareCenter rareTip) binary C) :
    ((1984:ℝ)/1951)^t ≤ C := packed_cost (ring_packing t) h

def step (i j : Site t) : Prop := nextSite i = j

theorem walk_site (i : Site t) :
    Relation.ReflTransGen step ((0:Fin t),false) i := by
  have g : ∀ n : ℕ, Relation.ReflTransGen step ((0:Fin t),false) ((Fin.ofNat t n),false) := by
    intro n
    induction n with
    | zero => rw [Fin.ofNat_zero]
    | succ n ih =>
      have eq : Fin.ofNat t (n+1) = Fin.ofNat t n + 1 := by
        apply Fin.ext
        simp [Fin.val_add,Fin.ofNat, Nat.add_mod]
      rw [eq]
      exact (ih.tail (c:=((Fin.ofNat t n),true)) rfl).tail rfl
  rcases i with ⟨j,b⟩
  have h := g j.val
  rw [Fin.ofNat_val_eq_self] at h
  cases b
  · exact h
  · exact h.tail rfl

theorem no_uniform_cycle_cost (C : ℝ) :
    ∃ t : ℕ, ∃ _ : NeZero t, ¬ Atomic (ringPattern t) (sides rareCenter rareTip) binary C := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 1984/1951)
  have z : C < ((1984:ℝ)/1951)^(n+1) :=
    h.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  exact ⟨n+1,inferInstance,fun m => z.not_ge (cycle_cost m)⟩

end FormalResearch.Discrete.Paths.Fan
