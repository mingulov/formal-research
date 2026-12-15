import Mathlib.Data.Real.Basic

/-!
# Pointwise predecessor dominance for consecutive atomic requests

A word is a list of distinct item identities; an item has one fixed weight.
Prefix means literal list prefix, not multiset overlap. The original layout
is arbitrary, and one new layout must simultaneously cover every old match.
-/

noncomputable section
namespace FormalResearch.Discrete.Chronology

variable {ι : Type*} {w : ι → ℝ} {a b c u v : List ι} {h : ℝ} {x : ι}

def mass (w : ι → ℝ) (u : List ι) := (u.map w).sum

def Hit (w : ι → ℝ) (h : ℝ) (a b : List ι) : Prop :=
  ∃ u, u <+: a ∧ u <+: b ∧ h ≤ mass w u

def Ends (a : List ι) (x : ι) : Prop := ∃ v, a = v ++ [x]

theorem prefix_chain (ha : a <+: c) (hb : b <+: c) (len : a.length ≤ b.length) :
    a <+: b := by
  apply List.prefix_iff_eq_take.mpr
  rw [List.prefix_iff_eq_take.mp hb,List.take_take,min_eq_left len]
  exact List.prefix_iff_eq_take.mp ha

theorem Hit.trans (hab : Hit w h a b) (hbc : Hit w h b c) : Hit w h a c := by
  obtain ⟨u,ua,ub,hu⟩ := hab
  obtain ⟨v,vb,vc,hv⟩ := hbc
  rcases le_total u.length v.length with le | le
  · exact ⟨u,ua,(prefix_chain ub vb le).trans vc,hu⟩
  · exact ⟨v,(prefix_chain vb ub le).trans ua,vc,hv⟩

theorem mass_perm (w : ι → ℝ) (hp : a.Perm b) : mass w a = mass w b := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [mass,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap x y l => simp only [mass,List.map_cons,List.sum_cons,add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem mass_filter (hw : ∀ i, 0 ≤ w i) (p : ι → Bool) (a : List ι) :
    mass w (a.filter p) ≤ mass w a := by
  induction a with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · simp only [mass,List.map_cons,List.sum_cons] at *
      exact add_le_add_right ih _
    · exact ih.trans (le_add_of_nonneg_left (hw x))

open scoped Classical

/-- Stable promotion: emit an ordered common word, then old items not in it. -/
def promote (u a : List ι) := u ++ a.filter (fun x => decide (x ∉ u))

theorem mem_promote : x ∈ promote u a ↔ x ∈ u ∨ x ∈ a := by
  simp only [promote,List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases hx : x ∈ u <;> simp [hx]

theorem nodup_promote (hu : u.Nodup) (ha : a.Nodup) : (promote u a).Nodup := by
  refine List.nodup_append.mpr ⟨hu,ha.sublist List.filter_sublist,?_⟩
  intro i hi j hj eq
  subst j
  exact (of_decide_eq_true (List.mem_filter.mp hj).2) hi

theorem promote_perm (hu : u.Nodup) (ha : a.Nodup) (sub : u ⊆ a) :
    (promote u a).Perm a := by
  apply (List.perm_ext_iff_of_nodup (nodup_promote hu ha) ha).mpr
  intro x
  rw [mem_promote]
  exact ⟨fun h => h.elim (@sub x) id,Or.inr⟩

theorem mass_subset (hw : ∀ i, 0 ≤ w i) (hu : u.Nodup) (ha : a.Nodup) (sub : u ⊆ a) :
    mass w u ≤ mass w a := by
  let p := fun x => decide (x ∈ u)
  have hp : u.Perm (a.filter p) := by
    apply (List.perm_ext_iff_of_nodup hu (ha.sublist List.filter_sublist)).mpr
    intro x
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩
  exact (mass_perm _ hp).le.trans (mass_filter hw p a)

theorem promote_prefix (u : List ι) (ha : a <+: b) : promote u a <+: promote u b := by
  obtain ⟨r,hr⟩ := ha
  exact ⟨r.filter (fun x => decide (x ∉ u)),by simp [promote,← hr]⟩

/-- Promoting the same word in two rows never loses any existing raw hit. -/
theorem Hit.promote_both (hit : Hit w h a b) (hw : ∀ i, 0 ≤ w i)
    (hu : u.Nodup) (ha : a.Nodup) : Hit w h (promote u a) (promote u b) := by
  obtain ⟨v,va,vb,hv⟩ := hit
  have nd := ha.sublist va.sublist
  exact ⟨promote u v,promote_prefix u va,promote_prefix u vb,
    hv.trans (mass_subset hw nd (nodup_promote hu nd) (fun _ hx => mem_promote.mpr (.inr hx)))⟩

/-- If a prefix of a distinct row already contains its last item, it is the row. -/
theorem prefix_with_last (nd : a.Nodup) (last : Ends a x) (p : u <+: a) (mem : x ∈ u) :
    u = a := by
  obtain ⟨v,rfl⟩ := last
  by_cases le : u.length ≤ v.length
  · have h := (prefix_chain p (List.prefix_append v [x]) le).subset mem
    exact ((List.nodup_append.mp nd).2.2 x h x (by simp) rfl).elim
  · exact p.eq_of_length_le (by rw [List.length_append]; simp; omega)

/-- A terminal outside the promoted word remains last. A terminal inside it
is safe when the word is a prefix of the original row: promotion then restores
that row exactly. -/
theorem ends_promote (nd : a.Nodup) (orig : Ends a x) (perm : b.Perm a)
    (last : Ends b x) (agree : x ∈ u → u <+: a) : Ends (promote u b) x := by
  by_cases mem : x ∈ u
  · have eq := prefix_with_last nd orig (agree mem) mem
    subst u
    have clean : b.filter (fun y => decide (y ∉ a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      simp [perm.mem_iff.mp hy]
    simpa only [promote,clean,List.append_nil] using orig
  · obtain ⟨v,rfl⟩ := last
    exact ⟨promote u v,by simp [promote,List.filter_append,mem]⟩

abbrev Layout (ι : Type*) := ℕ → List ι

/-- Fixed ordering of rows 0 through last, inclusive. There is no ordering
assumption on the contents of a row and no online/causal constraint. -/
structure Problem (rows : Layout ι) (wish : ℕ → ι → Prop) (last : ℕ) : Prop where
  distinct : ∀ i, i ≤ last → (rows i).Nodup
  runs : ∀ i k j, i ≤ k → k ≤ j → j ≤ last →
    ∀ x, x ∈ rows i → x ∈ rows j → x ∈ rows k
  satisfied : ∀ i, i ≤ last → ∀ x, wish i x → Ends (rows i) x
  endpoint : ∀ k, k ≤ last → ∀ x, wish k x →
    (∀ i, i < k → x ∉ rows i) ∨ ∀ j, k < j → j ≤ last → x ∉ rows j

variable {rows out : Layout ι} {wish : ℕ → ι → Prop} {d : ℕ → ℝ}
    {last i j k s : ℕ}

/-- A historical trajectory may use a different earlier witness on each row. -/
def Historical (w : ι → ℝ) (rows : Layout ι) (last : ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ j, 0 < j → j ≤ last → ∃ s < j, Hit w (d j) (rows s) (rows j)

/-- Desired output on an inclusive block. Every internal edge must use its
immediate predecessor, with no change to row contents or selected terminals. -/
structure Realizes (w : ι → ℝ) (rows : Layout ι) (wish : ℕ → ι → Prop) (d : ℕ → ℝ)
    (i j : ℕ) (out : Layout ι) : Prop where
  perm : ∀ k, i ≤ k → k ≤ j → (out k).Perm (rows k)
  ends : ∀ k, i ≤ k → k ≤ j → ∀ x, wish k x → Ends (out k) x
  edges : ∀ k, i < k → k ≤ j → Hit w (d k) (out (k-1)) (out k)

/-- Trace historical witnesses back to the first row at or before i.
Prefix transitivity, not transitivity of ordinary set overlap, is essential. -/
theorem Historical.trace (hist : Historical w rows last d) {j : ℕ}
    (hij : i < j) (bound : j ≤ last) (low : ∀ k, i < k → k ≤ j → h ≤ d k) :
    ∃ s ≤ i, Hit w h (rows s) (rows j) := by
  obtain ⟨t,ht,u,ut,uj,hu⟩ := hist j (by omega) bound
  have hit : Hit w h (rows t) (rows j) := ⟨u,ut,uj,(low j hij le_rfl).trans hu⟩
  by_cases le : t ≤ i
  · exact ⟨t,le,hit⟩
  obtain ⟨s,hs,old⟩ := Historical.trace hist (j := t) (by omega) (by omega)
    (fun k hk hk' => low k hk (by omega))
  exact ⟨s,hs,old.trans hit⟩
termination_by j
decreasing_by omega

/-- The selected word cannot capture a protected *interior* terminal. -/
theorem Problem.compatible (p : Problem rows wish last) (hs : s ≤ k)
    (hk : k ≤ j) (hj : j ≤ last) (us : u <+: rows s) (uj : u <+: rows j)
    (hwish : wish k x) (hx : x ∈ u) : u <+: rows k := by
  rcases p.endpoint k (by omega) x hwish with first | final
  · have : k = s := by
      by_contra ne
      exact first s (by omega) (us.subset hx)
    exact this.symm ▸ us
  · have : k = j := by
      by_contra ne
      exact final j (by omega) hj (uj.subset hx)
    exact this.symm ▸ uj

/-- Weakest internal edge, with no restriction on ties or signs. -/
theorem weakest (d : ℕ → ℝ) (i j : ℕ) (hij : i < j) :
    ∃ k, i < k ∧ k ≤ j ∧ ∀ t, i < t → t ≤ j → d k ≤ d t := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i < j
    · obtain ⟨k,hi,hk,low⟩ := ih h
      rcases le_total (d k) (d (j+1)) with g | g
      · refine ⟨k,hi,by omega,?_⟩
        intro t ht hj
        by_cases e : t = j+1
        · rw [e]; exact g
        · exact low t ht (by omega)
      · refine ⟨j+1,hij,le_rfl,?_⟩
        intro t ht hj
        by_cases e : t = j+1
        · rw [e]
        · exact g.trans (low t ht (by omega))
    · refine ⟨j+1,hij,le_rfl,?_⟩
      intro t ht hj
      rw [show t = j+1 by omega]

/-- Merge two adjacent solutions by *one common* stable promotion. -/
theorem Problem.join (p : Problem rows wish last) (hw : ∀ i, 0 ≤ w i)
    {left right : Layout ι} (_hi : i < k) (_hk : k ≤ j) (hj : j ≤ last)
    (l : Realizes w rows wish d i (k-1) left) (r : Realizes w rows wish d k j right)
    (hs : s ≤ i) (hit : Hit w (d k) (rows s) (rows j)) :
    ∃ out, Realizes w rows wish d i j out := by
  obtain ⟨u,us,uj,hu⟩ := hit
  have nd := (p.distinct j hj).sublist uj.sublist
  let mid : Layout ι := fun t => if t < k then left t else right t
  have sub (t : ℕ) (a : i ≤ t) (b : t ≤ j) : u ⊆ rows t :=
    fun x hx => p.runs s t j (by omega) b hj x (us.subset hx) (uj.subset hx)
  have old (t : ℕ) (a : i ≤ t) (b : t ≤ j) : (mid t).Perm (rows t) := by
    unfold mid
    split
    · exact l.perm t a (by omega)
    · exact r.perm t (by omega) b
  have mid_nd (t : ℕ) (a : i ≤ t) (b : t ≤ j) : (mid t).Nodup :=
    (old t a b).symm.nodup (p.distinct t (by omega))
  refine ⟨fun t => promote u (mid t),?_,?_,?_⟩
  · intro t a b
    exact (promote_perm nd (mid_nd t a b)
      (fun x hx => (old t a b).mem_iff.mpr (sub t a b hx))).trans (old t a b)
  · intro t a b x h
    apply ends_promote (p.distinct t (by omega)) (p.satisfied t (by omega) x h) (old t a b)
    · unfold mid
      split
      · exact l.ends t a (by omega) x h
      · exact r.ends t (by omega) b x h
    · exact p.compatible (by omega) b hj us uj h
  · intro t a b
    by_cases eq : t = k
    · subst t
      exact ⟨u,List.prefix_append _ _,List.prefix_append _ _,hu⟩
    · apply Hit.promote_both _ hw nd (mid_nd _ (by omega) (by omega))
      by_cases lt : t < k
      · simp only [mid,if_pos lt,if_pos (show t-1 < k by omega)]
        exact l.edges t a (by omega)
      · simp only [mid,if_neg lt,if_neg (show ¬t-1 < k by omega)]
        exact r.edges t (by omega) b

theorem Problem.realize (p : Problem rows wish last) (hw : ∀ i, 0 ≤ w i)
    (hist : Historical w rows last d) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ last) :
    ∃ out, Realizes w rows wish d i j out := by
  by_cases eq : i = j
  · refine ⟨rows,fun _ _ _ => List.Perm.refl _,?_,?_⟩
    · intro t a b x hx
      exact p.satisfied t (by omega) x hx
    · intro t a b
      omega
  obtain ⟨k,hi,hk,low⟩ := weakest d i j (by omega)
  obtain ⟨s,hs,hit⟩ := hist.trace (i := i) (by omega) hj low
  obtain ⟨left,l⟩ := Problem.realize p hw hist i (k-1) (by omega) (by omega)
  obtain ⟨right,r⟩ := Problem.realize p hw hist k j hk hj
  exact p.join hw hi hk hj l r hs hit
termination_by j-i
decreasing_by all_goals omega

/-- Number of items in the longest prefix with *any* earlier witness. -/
def longest (rows : Layout ι) (j : ℕ) :=
  Nat.findGreatest (fun k => ∃ s < j, (rows j).take k <+: rows s) (rows j).length

def history (w : ι → ℝ) (rows : Layout ι) (j : ℕ) :=
  mass w ((rows j).take (longest rows j))

theorem historical_history (w : ι → ℝ) (rows : Layout ι) (last : ℕ) :
    Historical w rows last (history w rows) := by
  intro j hj _
  have ok : ∃ s < j, (rows j).take (longest rows j) <+: rows s := by
    apply Nat.findGreatest_spec (P := fun k => ∃ s < j, (rows j).take k <+: rows s)
      (m := 0) (Nat.zero_le (rows j).length)
    exact ⟨0,hj,by simp⟩
  obtain ⟨s,hs,pref⟩ := ok
  exact ⟨s,hs,_,pref,List.take_prefix _ _,le_rfl⟩

/-- Longest by item count also maximizes raw weight; negative weights would
invalidate this implication. -/
theorem mass_le_history (hw : ∀ i, 0 ≤ w i) (nd : (rows j).Nodup)
    (hs : s < j) (us : u <+: rows s) (uj : u <+: rows j) :
    mass w u ≤ history w rows j := by
  have bound : u.length ≤ longest rows j := by
    apply Nat.le_findGreatest uj.length_le
    exact ⟨s,hs,by rw [← List.prefix_iff_eq_take.mp uj]; exact us⟩
  have pref := List.take_prefix (longest rows j) (rows j)
  have short : u.length ≤ ((rows j).take (longest rows j)).length := by
    rw [List.length_take]
    exact le_min bound uj.length_le
  exact mass_subset hw (nd.sublist uj.sublist) (nd.sublist pref.sublist)
    (prefix_chain uj pref short).subset

/-- One predecessor-only layout simultaneously dominates every full-history
hit on every row. The terminal requests are preserved by the same layout.

The separately proposed expected-linear implementation is not asserted here. -/
theorem pointwise_predecessor_dominance (p : Problem rows wish last) (hw : ∀ i, 0 ≤ w i) :
    ∃ out : Layout ι,
      (∀ j, j ≤ last → (out j).Perm (rows j)) ∧
      (∀ j, j ≤ last → ∀ x, wish j x → Ends (out j) x) ∧
      (∀ j, 0 < j → j ≤ last → Hit w (history w rows j) (out (j-1)) (out j)) ∧
      ∀ j, 0 < j → j ≤ last → ∀ s, s < j → ∀ u, u <+: rows s → u <+: rows j →
        ∃ v, v <+: out (j-1) ∧ v <+: out j ∧ mass w u ≤ mass w v := by
  obtain ⟨out,h⟩ := p.realize hw (historical_history w rows last) 0 last (Nat.zero_le _) le_rfl
  refine ⟨out,fun j => h.perm j (Nat.zero_le _),fun j => h.ends j (Nat.zero_le _),h.edges,?_⟩
  intro j hj hlast s hs u us uj
  obtain ⟨v,left,right,bound⟩ := h.edges j hj hlast
  exact ⟨v,left,right,(mass_le_history hw (p.distinct j hlast) hs us uj).trans bound⟩

/-- If the entire old first and last rows are the atomic singleton [0], they
share unit credit. In contrast, with the rows [0], [1,0], [0], protecting the
middle terminal 0 rules out that credit under *every* admissible permutation.
The middle terminal is neither the first nor the last occurrence. -/
theorem interior_terminal_obstruction :
    Hit (fun _ : ℕ => (1 : ℝ)) 1 [0] [0] ∧
    ∀ a b : List ℕ, a.Perm [1,0] → b.Perm [0] → Ends a 0 →
      ¬Hit (fun _ : ℕ => (1 : ℝ)) 1 a b := by
  refine ⟨⟨[0],List.prefix_rfl,List.prefix_rfl,by simp [mass]⟩,?_⟩
  intro a b ha hb terminal hit
  rw [List.perm_singleton.mp hb] at hit
  obtain ⟨u,ua,ub,credit⟩ := hit
  have ne : u ≠ [] := by
    intro e
    simp [e,mass] at credit
    exact (not_le_of_gt zero_lt_one) credit
  have eq := ub.eq_of_length_le (by
    have := mt List.eq_nil_of_length_eq_zero ne
    rw [List.length_singleton]
    omega)
  subst u
  have nd := ha.symm.nodup (by simp)
  have := prefix_with_last nd terminal ua (by simp)
  have size := ha.length_eq
  rw [← this] at size
  contradiction

/-- Without contiguous lifetimes, even [0], [], [0] separates the models. -/
theorem gap_obstruction :
    Hit (fun _ : ℕ => (1 : ℝ)) 1 [0] [0] ∧
    ∀ a b : List ℕ, a.Perm [] → b.Perm [0] → ¬Hit (fun _ : ℕ => (1 : ℝ)) 1 a b := by
  refine ⟨interior_terminal_obstruction.1,?_⟩
  rintro a b ha _ ⟨u,ua,_,credit⟩
  rw [ha.eq_nil] at ua
  simp [List.eq_nil_of_prefix_nil ua,mass] at credit
  exact (not_le_of_gt zero_lt_one) credit

end FormalResearch.Discrete.Chronology
