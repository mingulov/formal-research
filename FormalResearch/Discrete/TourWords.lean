import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Translation-invariant tours as words in the additive group

The vertices of a word are the starting points of its successive edges.
A cycle modulo H visits every H-coset in exactly H.index steps and its
total displacement lies in H. In particular at the zero subgroup this
is a literal Hamiltonian cycle, not a closed walk with repeats.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]


structure Metric (G : Type) [AddCommGroup G] where
  w : G → ℝ
  zero : w 0 = 0
  pos : ∀ a, a ≠ 0 → 0 < w a
  triangle : ∀ a b, w (a+b) ≤ w a + w b

def Metric.Symmetric (c : Metric G) := ∀ a, c.w (-a) = c.w a

def cost (c : Metric G) (l : List G) : ℝ := (l.map c.w).sum

def Hits (H : AddSubgroup G) : List G → G → Prop
  | [],_ => False
  | a::l,x => x ∈ H ∨ Hits H l (x-a)

def Spans (H : AddSubgroup G) (l : List G) := ∀ x, Hits H l x

structure Cycle (H : AddSubgroup G) (l : List G) : Prop where
  size : l.length = H.index
  covers : Spans H l
  closed : l.sum ∈ H

def starts : List G → List G
  | [] => []
  | a::l => 0 :: (starts l).map (fun x => a + x)

variable {c : Metric G} {H K : AddSubgroup G} {l m : List G} {x y g : G}

theorem Metric.nonneg (c : Metric G) (a : G) : 0 ≤ c.w a := by
  by_cases h : a = 0
  · rw [h,c.zero]
  exact (c.pos a h).le

theorem Metric.nsmul (c : Metric G) (n : ℕ) (g : G) : c.w (n • g) ≤ (n:ℝ)*c.w g := by
  induction n with
  | zero => simp [c.zero]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ]
    linarith [c.triangle (n • g) g]

theorem cost_cons (c : Metric G) (g : G) (l : List G) :
    cost c (g::l) = c.w g + cost c l := by simp [cost]

theorem cost_append (c : Metric G) (l m : List G) :
    cost c (l++m) = cost c l + cost c m := by simp [cost]

theorem cost_singleton (c : Metric G) (g : G) : cost c [g] = c.w g := by simp [cost]

theorem cost_repeat (c : Metric G) (n : ℕ) (g : G) :
    cost c (List.replicate n g) = (n:ℝ)*c.w g := by
  simp [cost,List.sum_replicate,nsmul_eq_mul]

theorem hits_append (H : AddSubgroup G) (l m : List G) (x : G) :
    Hits H (l++m) x ↔ Hits H l x ∨ Hits H m (x-l.sum) := by
  induction l generalizing x with
  | nil => simp [Hits]
  | cons a l ih =>
    rw [List.cons_append,Hits,Hits,ih,List.sum_cons,or_assoc,sub_add_eq_sub_sub]

theorem hits_singleton (H : AddSubgroup G) (a x : G) :
    Hits H [a] x ↔ x ∈ H := by simp [Hits]

theorem hits_start (H : AddSubgroup G) (h : l ≠ []) (hx : x ∈ H) : Hits H l x := by
  cases l with
  | nil => contradiction
  | cons a l => exact .inl hx

theorem hits_congr (l : List G) (d : x-y ∈ H) : Hits H l x ↔ Hits H l y := by
  induction l generalizing x y with
  | nil => simp [Hits]
  | cons a l ih =>
    rw [Hits,Hits]
    apply or_congr
    · constructor
      · intro h
        have g := H.sub_mem h d
        simpa using g
      · intro h
        have g := H.add_mem d h
        simpa using g
    · apply ih
      rwa [show x-a-(y-a)=x-y by abel]

theorem hits_repeat (H : AddSubgroup G) (g a : G) (l : List G) {j n : ℕ}
    (h : j ≤ n) : Hits H (List.replicate n g ++ a::l) (j • g) := by
  induction j generalizing n with
  | zero => exact hits_start H (by simp) (by simp)
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ,List.cons_append,Hits,succ_nsmul,add_sub_cancel_right]
      exact .inr (ih (by omega))

theorem starts_size (l : List G) : (starts l).length = l.length := by
  induction l <;> simp_all [starts]

theorem starts_append (l m : List G) :
    starts (l++m) = starts l ++ (starts m).map (fun x => l.sum + x) := by
  induction l with
  | nil => simp [starts]
  | cons a l ih =>
    simp only [List.cons_append,starts,ih,List.map_append,List.map_map,List.sum_cons]
    simp [Function.comp_def,add_assoc]

theorem hits_zero (l : List G) (x : G) : Hits ⊥ l x ↔ x ∈ starts l := by
  induction l generalizing x with
  | nil => simp [Hits,starts]
  | cons a l ih =>
    rw [Hits,ih,starts,List.mem_cons,List.mem_map,AddSubgroup.mem_bot]
    apply or_congr_right
    constructor
    · exact fun h => ⟨_,h,by abel⟩
    · rintro ⟨b,h,rfl⟩
      simpa only [add_sub_cancel_left] using h

theorem Cycle.hamiltonian [Fintype G] (h : Cycle ⊥ l) :
    (starts l).Nodup ∧ (∀ x, x ∈ starts l) ∧ l.sum = 0 := by
  classical
  have full : ∀ x, x ∈ starts l := fun x => (hits_zero _ _).mp (h.covers x)
  have eq : (starts l).toFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
    List.mem_toFinset.mpr (full x)
  refine ⟨(Multiset.toFinset_card_eq_card_iff_nodup (m:=(starts l : Multiset G))).mp ?_,full,
    AddSubgroup.mem_bot.mp h.closed⟩
  change (starts l).toFinset.card = (starts l).length
  rw [eq,Finset.card_univ,starts_size,h.size,AddSubgroup.index_bot,Nat.card_eq_fintype_card]

theorem zero_last_of_nodup (h : (starts l).Nodup) (hz : 0 ∈ l) :
    ∃ p, l = p++[0] := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [starts,List.nodup_cons] at h
    rcases List.mem_cons.mp hz with z | z
    · subst a
      cases l with
      | nil => exact ⟨[],rfl⟩
      | cons a l => exfalso; exact h.1 (List.mem_map.mpr ⟨0,by simp [starts],by simp⟩)
    · obtain ⟨p,hp⟩ := ih h.2.of_map z
      exact ⟨a::p,by rw [hp,List.cons_append]⟩

theorem Cycle.no_zero [Fintype G] (h : Cycle ⊥ l) (hn : 2 ≤ Nat.card G) : 0 ∉ l := by
  intro hz
  obtain ⟨p,rfl⟩ := zero_last_of_nodup h.hamiltonian.1 hz
  have closed := h.hamiltonian.2.2
  simp at closed
  have size := h.size
  rw [AddSubgroup.index_bot,List.length_append,List.length_singleton] at size
  have nd := h.hamiltonian.1
  rw [starts_append,closed] at nd
  have sep := (List.nodup_append.mp nd).2.2
  have h0 : (0:G) ∈ starts p := by
    cases p with
    | nil => simp only [List.length_nil] at size; omega
    | cons a l => simp [starts]
  exact sep 0 h0 0 (by simp [starts]) rfl

omit [AddCommGroup G] in
theorem split_last (hl : l ≠ []) : ∃ p a, l = p ++ [a] := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · exact ⟨[],a,by rw [h];rfl⟩
    obtain ⟨p,b,e⟩ := ih h
    exact ⟨a::p,b,by rw [e,List.cons_append]⟩

/-- Absorb a correction in the last edge; no start vertex is changed. -/
theorem close_word (c : Metric G) (span : Spans H l) (size : l.length = H.index)
    (d : G) (hd : l.sum+d ∈ H) :
    ∃ t, Cycle H t ∧ cost c t ≤ cost c l + c.w d := by
  have ne : l ≠ [] := by
    intro h
    subst l
    exact span 0
  obtain ⟨p,a,rfl⟩ := split_last ne
  refine ⟨p++[a+d],⟨by simpa using size,?_,?_⟩,?_⟩
  · intro x
    simpa only [hits_append,hits_singleton] using span x
  · simpa [List.sum_append,add_assoc] using hd
  · rw [cost_append,cost_append,cost_singleton,cost_singleton]
    linarith [c.triangle a d]


end FormalResearch.Discrete.AbelianTSP
