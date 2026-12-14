import FormalResearch.Discrete.TourCuts

/-!
# Lifting a quotient cycle through a cyclic extension

Insert r−1 cheap moves at each start. The resulting word still has
exactly the right number of edges. A correction can be absorbed in
the last edge. When the old displacement is literally zero and the
old length is even, opposite signs make any correction unnecessary.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

variable {H K : AddSubgroup G} {r : ℕ} {a : G} {l m u v : List G}
  {c : Metric G}

structure Refines (H K : AddSubgroup G) (l u : List G) : Prop where
  diff : u.sum - l.sum ∈ K
  hits : ∀ x, Hits K l x → Hits H u x

theorem Refines.append (f : Refines H K l u) (g : Refines H K m v) :
    Refines H K (l++m) (u++v) := by
  constructor
  · rw [List.sum_append,List.sum_append,
      show u.sum+v.sum-(l.sum+m.sum)=(u.sum-l.sum)+(v.sum-m.sum) by abel]
    exact K.add_mem f.diff g.diff
  intro x hx
  rw [hits_append] at hx ⊢
  rcases hx with h|h
  · exact .inl (f.hits x h)
  apply Or.inr
  apply g.hits
  refine (hits_congr m ?_).mp h
  rw [show x-l.sum-(x-u.sum)=u.sum-l.sum by abel]
  exact f.diff

def expansion (r : ℕ) (a : G) (l : List G) : List G :=
  l.flatMap (fun x => List.replicate (r-1) a ++ [x])

theorem Extension.refines (e : Extension H K a r) (l : List G) :
    Refines H K l (expansion r a l) := by
  induction l with
  | nil => exact ⟨by simp [expansion],fun _ h => False.elim h⟩
  | cons x l ih =>
    have h : Refines H K [x] (List.replicate (r-1) a ++ [x]) := by
      constructor
      · simpa [List.sum_replicate] using K.nsmul_mem e.inside (r-1)
      intro y hy
      obtain ⟨j,hj,h⟩ := e.span y ((hits_singleton _ _ _).mp hy)
      exact (hits_congr _ h).mpr (hits_repeat H a x [] (by omega))
    exact h.append ih

theorem Extension.length (e : Extension H K a r) (l : List G) :
    (expansion r a l).length = r*l.length := by
  have two := e.two
  induction l with
  | nil => simp [expansion]
  | cons x l ih =>
    change ((List.replicate (r-1) a ++ [x]) ++ expansion r a l).length = _
    rw [List.length_append,List.length_append,List.length_replicate,List.length_singleton,
      ih,List.length_cons,Nat.mul_succ]
    omega

theorem expansion_sum (r : ℕ) (a : G) (l : List G) :
    (expansion r a l).sum = l.sum + l.length • ((r-1) • a) := by
  induction l with
  | nil => simp [expansion]
  | cons x l ih =>
    change ((List.replicate (r-1) a ++ [x]) ++ expansion r a l).sum = _
    rw [List.sum_append,List.sum_append,List.sum_replicate,List.sum_singleton,ih,
      List.sum_cons,List.length_cons,succ_nsmul]
    abel

theorem Extension.expansion_cost (e : Extension H K a r) (c : Metric G) (l : List G) :
    cost c (expansion r a l) = (l.length:ℝ)*((r:ℝ)-1)*c.w a + cost c l := by
  have h : 1 ≤ r := le_trans (by decide) e.two
  induction l with
  | nil => simp [expansion]
  | cons x l ih =>
    change cost c ((List.replicate (r-1) a ++ [x]) ++ expansion r a l) = _
    rw [cost_append,cost_append,cost_repeat,cost_singleton,ih,cost_cons,
      List.length_cons,Nat.cast_succ,Nat.cast_sub h,Nat.cast_one]
    ring

theorem Extension.basic_cycle (e : Extension H ⊤ a r) (c : Metric G) :
    Cycle H (List.replicate r a) ∧ cost c (List.replicate r a) = (r:ℝ)*c.w a := by
  refine ⟨⟨by simp [e.factor,AddSubgroup.index_top],?_,by simpa [List.sum_replicate]
    using e.turns⟩,cost_repeat _ _ _⟩
  intro x
  obtain ⟨j,hj,h⟩ := e.span x (by trivial)
  apply (hits_congr _ h).mpr
  rw [show r = (r-1)+1 by omega,List.replicate_succ']
  exact hits_repeat H a a [] (by omega)

/-- Literal zero displacement, stronger than closure modulo H. -/
structure Balanced (H : AddSubgroup G) (l : List G) : Prop extends Cycle H l where
  exact_sum : l.sum = 0

def inc (c : Metric G) (K : AddSubgroup G) (r : ℕ) (a : G) :=
  (K.index:ℝ)*((r:ℝ)-1)*c.w a

theorem Extension.lift_balanced (e : Extension H K a r) (sym : c.Symmetric)
    (old : Balanced K l) (ev : Even K.index) :
    ∃ t, Balanced H t ∧ cost c t = inc c K r a + cost c l := by
  obtain ⟨n,hn⟩ := ev
  let u := l.take n
  let v := l.drop n
  have len : l.length = n+n := old.size.trans hn
  have hu : u.length = n := by simp [u,len]
  have hv : v.length = n := by simp [v,len]
  have join : u++v = l := List.take_append_drop _ _
  have f := (e.refines u).append (e.flip.refines v)
  rw [join] at f
  have total : (expansion r a u ++ expansion r (-a) v).sum = 0 := by
    have eq := old.exact_sum
    rw [← join,List.sum_append] at eq
    rw [List.sum_append,expansion_sum,expansion_sum,hu,hv,smul_neg,smul_neg]
    calc
      _ = u.sum+v.sum := by abel
      _ = 0 := eq
  refine ⟨_,⟨⟨?_,fun x => f.hits x (old.covers x),by rw [total]; exact H.zero_mem⟩,total⟩,?_⟩
  · rw [List.length_append,e.length,e.flip.length,hu,hv,e.factor,hn,mul_add]
  · unfold inc
    rw [cost_append,e.expansion_cost,e.flip.expansion_cost,hu,hv,sym,← join,cost_append,
      hn,Nat.cast_add]
    ring

theorem Extension.lift_with (e : Extension H K a r) (c : Metric G)
    (old : Cycle K l) (b : ℝ)
    (reach : ∀ x, x ∈ K → ∃ d, x-d ∈ H ∧ c.w d ≤ b) :
    ∃ t, Cycle H t ∧ cost c t ≤ inc c K r a + cost c l + b := by
  have f := e.refines l
  have inside : (expansion r a l).sum ∈ K := by
    simpa using K.add_mem f.diff old.closed
  obtain ⟨d,hd,hc⟩ := reach _ (K.neg_mem inside)
  have closed : (expansion r a l).sum+d ∈ H := by
    have h := H.neg_mem hd
    simpa [sub_eq_add_neg,add_comm] using h
  obtain ⟨t,tour,le⟩ := close_word c (H:=H) (l:=expansion r a l)
    (fun x => f.hits x (old.covers x)) (by rw [e.length,old.size,e.factor]) d closed
  refine ⟨t,tour,le.trans ?_⟩
  rw [e.expansion_cost,old.size]
  exact add_le_add le_rfl hc

theorem Extension.lift_directed (e : Extension H K a r) (c : Metric G) (old : Cycle K l) :
    ∃ t, Cycle H t ∧ cost c t ≤ inc c K r a + cost c l + ((r:ℝ)-1)*c.w a := by
  apply e.lift_with c old
  intro x hx
  obtain ⟨j,hj,h⟩ := e.span x hx
  refine ⟨_,h,(c.nsmul j a).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (c.nonneg a)
  have le : j+1 ≤ r := hj
  have hc : (j:ℝ)+1 ≤ r := by exact_mod_cast le
  linarith

theorem Extension.lift_symmetric (e : Extension H K a r) (sym : c.Symmetric)
    (old : Cycle K l) :
    ∃ t, Cycle H t ∧ cost c t ≤ inc c K r a + cost c l + ((r/2:ℕ):ℝ)*c.w a := by
  apply e.lift_with c old
  intro x hx
  obtain ⟨j,hj,h⟩ := e.span x hx
  by_cases le : j ≤ r/2
  · exact ⟨_,h,(c.nsmul j a).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le) (c.nonneg _))⟩
  have hm : r-j ≤ r/2 := by omega
  refine ⟨-((r-j) • a),?_,?_⟩
  · have eq : r • a = (r-j) • a + j • a := by
      rw [← add_smul,Nat.sub_add_cancel hj.le]
    have h' := H.add_mem h e.turns
    rw [eq] at h'
    rwa [show x - -((r-j) • a) = x-j • a + ((r-j) • a + j • a) by abel]
  rw [sym]
  exact (c.nsmul _ _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hm) (c.nonneg _))


end FormalResearch.Discrete.AbelianTSP
