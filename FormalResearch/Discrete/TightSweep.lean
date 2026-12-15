import FormalResearch.Discrete.TightModel

/-!
# One sweep is exactly one block of tight-cycle windows

A path from x to y that updates distinct coordinates is unique if it
exists: after each prefix it has y on updated coordinates and x on the
others. Thus fiber sums count assignments, not choices of witnesses.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] {r : ℕ} {w : E → Fin r → V}
variable {s : List (Fin r)} {i : Fin r} {x y z : E}

def Traceable (w : E → Fin r → V) (s : List (Fin r)) (x y : E) : Prop :=
  (∀ j ∉ s, w x j = w y j) ∧
  ∀ a b, s = a ++ b → ∃ z, ∀ j, w z j = if j ∈ a then w y j else w x j

omit [Fintype E] in
theorem trace_nil (hw : Function.Injective w) : Traceable w [] x y ↔ x = y := by
  constructor
  · intro h
    exact hw (funext fun j => h.1 j (by simp))
  rintro rfl
  exact ⟨fun _ _ => rfl,fun _ _ _ => ⟨x,fun _ => by simp⟩⟩

omit [Fintype E] in
theorem trace_tail (h : Traceable w (i::s) x y) :
    ∃ z, apart w i z = apart w i x ∧ Traceable w s z y := by
  obtain ⟨z,hz⟩ := h.2 [i] s rfl
  refine ⟨z,(apart_iff w i z x).mpr ?_,?_,?_⟩
  · intro j hj
    simp [hz,hj]
  · intro j hj
    by_cases v : j = i
    · simp [hz,v]
    rw [hz,if_neg (by simp [v]),h.1 j (by simp [v,hj])]
  intro a b e
  obtain ⟨u,hu⟩ := h.2 (i::a) b (by simp [e])
  refine ⟨u,fun j => ?_⟩
  by_cases v : j = i
  · simp [hu,hz,v]
  simp [hu,hz,v]

omit [Fintype E] in
theorem trace_cons (hi : i ∉ s) (e : apart w i z = apart w i x)
    (h : Traceable w s z y) : Traceable w (i::s) x y := by
  have v := (apart_iff _ _ _ _).mp e
  refine ⟨?_,?_⟩
  · intro j hj
    have d : j ≠ i := fun t => hj (List.mem_cons.mpr (Or.inl t))
    exact (v j d).symm.trans (h.1 _ (fun t => hj (List.mem_cons.mpr (Or.inr t))))
  intro a b he
  cases a with
  | nil => exact ⟨x,fun _ => by simp⟩
  | cons k a =>
    rw [List.cons_append] at he
    obtain ⟨rfl,r⟩ := List.cons.inj he
    obtain ⟨u,hu⟩ := h.2 a b r
    refine ⟨u,fun j => ?_⟩
    by_cases d : j = i
    · simp [hu,d,h.1 _ hi]
    simp [hu,d,v j d]

omit [Fintype E] in
theorem trace_unique (hw : Function.Injective w) (hi : i ∉ s) {z' : E}
    (a : apart w i z = apart w i x) (h : Traceable w s z y)
    (b : apart w i z' = apart w i x) (g : Traceable w s z' y) : z = z' := by
  apply hw
  funext j
  by_cases e : j = i
  · rw [e,h.1 _ hi,g.1 _ hi]
  exact (apart_iff _ _ _ _).mp (a.trans b.symm) _ e

theorem transfer_trace (hw : Function.Injective w) (hs : s.Nodup) (f : E → ℝ) (x : E) :
    transfer (apart w) s f x = ∑ y, if Traceable w s x y then f y else 0 := by
  induction s generalizing x with
  | nil =>
    simp_rw [trace_nil hw]
    rw [Fintype.sum_ite_eq,transfer]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    rw [transfer,cell]
    trans ∑ z, ∑ y, if apart w i z = apart w i x ∧ Traceable w s z y then f y else 0
    · apply sum_congr rfl
      intro z _
      by_cases d : apart w i z = apart w i x
      · simp [d,ih hs]
      simp [d]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    by_cases t : Traceable w (i::s) x y
    · obtain ⟨z,hz,sz⟩ := trace_tail t
      rw [if_pos t,sum_eq_single_of_mem z (mem_univ _)]
      · exact if_pos ⟨hz,sz⟩
      intro z' _ hne
      exact if_neg fun h => hne (trace_unique hw hi h.1 h.2 hz sz)
    rw [if_neg t]
    exact sum_eq_zero fun z _ => if_neg fun h => t (trace_cons hi h.1 h.2)

/-- The next block has already replaced the first k entries of the
current one. The order of the coordinates themselves never changes. -/
def mixedWord (x y : Fin r → V) (k : ℕ) (j : Fin r) :=
  if j.val < k then y j else x j

def Link (w : E → Fin r → V) (x y : E) : Prop :=
  ∀ k ≤ r, ∃ z : E, w z = mixedWord (w x) (w y) k

theorem mem_prefix (j : Fin r) (k : ℕ) :
    j ∈ (List.finRange r).take k ↔ j.val < k := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,e⟩
    rw [List.getElem_take,List.getElem_finRange] at e
    have h : i = j.val := congrArg Fin.val e
    rw [List.length_take,List.length_finRange] at hi
    omega
  · intro h
    have a : j.val < ((List.finRange r).take k).length := by
      rw [List.length_take,List.length_finRange]
      exact lt_min h j.isLt
    refine ⟨j.val,a,?_⟩
    rw [List.getElem_take,List.getElem_finRange]
    rfl

omit [Fintype E] in
theorem trace_link : Traceable w (List.finRange r) x y ↔ Link w x y := by
  constructor
  · intro h k _
    obtain ⟨z,hz⟩ := h.2 _ _ (List.take_append_drop k _).symm
    exact ⟨z,funext fun j => by rw [hz,mixedWord]; simp only [mem_prefix]⟩
  intro l
  refine ⟨fun j hj => False.elim (hj (List.mem_finRange _)),?_⟩
  intro a b hab
  have h : a.length ≤ r := by
    have e := congrArg List.length hab
    rw [List.length_finRange,List.length_append] at e
    omega
  obtain ⟨z,hz⟩ := l _ h
  have mem (j : Fin r) : j ∈ a ↔ j.val < a.length := by
    rw [← mem_prefix,hab,List.take_left]
  refine ⟨z,fun j => ?_⟩
  rw [hz,mixedWord]
  simp only [mem]

theorem sweep (hw : Function.Injective w) (f : E → ℝ) (x : E) :
    transfer (apart w) (List.finRange r) f x = ∑ y, if Link w x y then f y else 0 := by
  rw [transfer_trace hw (List.nodup_finRange _) f x]
  simp only [trace_link]

theorem transfer_tied (w : E → Fin r → V) (s : List (Fin r)) (f : E × E → ℝ) (z x : E) :
    transfer (key w) s f (z,x) = transfer (apart w) s (fun y => f (z,y)) x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [transfer,key,tied_cell,transfer]
    simp_rw [ih]

end FormalResearch.Discrete.Tight
