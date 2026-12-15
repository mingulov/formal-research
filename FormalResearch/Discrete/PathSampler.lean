import FormalResearch.Discrete.PathPrepare

/-!
# The partite path sampler

After forgetting the tilted anchor, redraw the last-part variables
independently conditional on all earlier labels. The marginal bound
is exact already at one copy of the relation.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {r : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem sees_push {f : Assignment (r+1) I V → ℝ} {S : Scope (r+1) I}
    (dep : Local S f) (y : Assignment r I V) : Sees (S 0) (fun x => f (push x y)) := by
  intro x z eq
  apply dep
  intro j
  cases j using Fin.cases
  · simpa only [push_zero] using eq
  simp

theorem earlier_local {f : Assignment (r+1) I V → ℝ} {S : Scope (r+1) I}
    (dep : Local S f) (b : Law (I → V)) :
    Local (earlier S) (fun y => b.av (fun x => f (push x y))) := by
  intro y z eq
  apply b.av_congr
  intro x _
  apply dep
  intro j
  cases j using Fin.cases
  · simp
  rename_i i
  simp only [push_succ]
  exact eq i

theorem redraw {A : Pattern (r+1) I E} {R : (Fin (r+1) → V) → Prop}
    {p : Fin (r+1) → Law V} {t : Law (Assignment r I V)}
    (prep : Prepared A p R t) : ∃ ν, Sampler A p R ν := by
  let k (y : Assignment r I V) := block (fun v => restrictLaw (p 0) (accepts A R v y))
  let merge (z : Assignment r I V × (I → V)) := push z.2 z.1
  let ν := (draw t k).map merge
  refine ⟨ν,?_,?_⟩
  · intro x hx
    obtain ⟨⟨y,z⟩,h,rfl⟩ := Law.preimage_pos _ _ x hx
    obtain ⟨hy,hz⟩ := draw_pos.mp h
    exact fits_push A R z y fun v => ((restrict_pos (prep.pos y hy v) _).mp
      (block_support hz v)).2
  intro S f dep supp
  let b := block (fun _ : I => p 0)
  let g (y : Assignment r I V) := b.av (fun x => f (push x y))
  let cost (y : Assignment r I V) (v : I) := -log (allowed (accepts A R v) (p 0) y)
  have row (y : Assignment r I V) (hy : 0 < t.p y) :
      Budget b (k y) (fun x => f (push x y)) (∑ v ∈ S 0, cost y v) := by
    refine row_budget (p 0) (fun v => accepts A R v y) (prep.pos y hy) (S 0)
      (sees_push dep y) ⟨fun _ => supp.1 _,?_⟩
    intro x hx
    exact supp.2 _ ((draw t k).map_pos merge (y,x) (draw_pos.mpr ⟨hy,hx⟩))
  have hs : t.Supports g :=
    ⟨fun y => av_nn b (fun x => supp.1 _),fun y hy => (row y hy).1⟩
  obtain ⟨a,c⟩ := prep.control (earlier S) g (earlier_local dep b) hs
  have cmp := av_support_le t
    (f := fun y => (k y).av (fun x => log (f (push x y))))
    (g := fun y => log (g y) + ∑ v ∈ S 0, cost y v) (fun y hy => (row y hy).2)
  rw [Law.av_add,av_sum] at cmp
  have paid : (∑ v ∈ S 0, t.av (fun y => cost y v)) ≤
      ∑ v ∈ S 0, -((charge A (paths (earlier A)) v : ℝ)*log (density p R)) :=
    sum_le_sum fun v _ => prep.pay v
  rw [sum_neg_distrib,← sum_mul] at paid
  unfold Budget ν
  rw [prior_push,Law.av_map,draw_av,paths_step,price_push,Nat.cast_add,Nat.cast_sum]
  refine ⟨a,?_⟩
  exact cmp.trans ((add_le_add c paid).trans_eq (by dsimp only [g,b]; ring))

theorem sampler (A : Pattern r I E) (p : Fin r → Law V)
    (R : (Fin r → V) → Prop) (h : 0 < density p R) : ∃ ν, Sampler A p R ν := by
  induction r with
  | zero =>
    refine ⟨prior p,?_,?_⟩
    · intro x _ e
      by_contra hn
      have empty (z : Fin 0 → V) : ¬R z := by
        rwa [Subsingleton.elim z (fun j => x j (A j e))]
      exact h.ne' (Law.mass_empty _ empty)
    intro S f _ hf
    simpa [Budget,price] using jensen hf
  | succ r ih =>
    obtain ⟨t,prep⟩ := prepare (A := A) h (fun z hz => ih (earlier A)
      (earlier p) (link R z) hz)
    exact redraw prep

def count (A : Pattern r I E) := price (paths A) (fun _ => univ)

theorem relation_pos (A : Pattern r I E) (p : Fin r → Law V)
    (R : (Fin r → V) → Prop) (h : 0 < density p R) :
    density p R ^ count A ≤ (prior p).mass (fits A R) := by
  obtain ⟨ν,hν⟩ := sampler A p R h
  let f (x) : ℝ := if fits A R x then 1 else 0
  have all (x) (hx : 0 < ν.p x) : f x = 1 := if_pos (hν.good x hx)
  have supp : ν.Supports f :=
    ⟨fun x => by unfold f; split <;> simp,fun x hx => by rw [all x hx]; exact zero_lt_one⟩
  have dep : Local (fun _ => univ) f := fun x y e => congrArg f
    (funext fun i => funext fun v => e i v (mem_univ _))
  obtain ⟨m,l⟩ := hν.control _ f dep supp
  have z : ν.av (fun x => log (f x)) = 0 := by
    rw [← ν.av_const 0]
    exact ν.av_congr fun x hx => by rw [all _ hx,log_one]
  rw [z] at l
  exact (Real.log_le_log_iff (pow_pos h _) m).mp (by
    rw [Real.log_pow]
    exact sub_nonneg.mp (by simpa only [sub_eq_add_neg,count] using l))

theorem relation_bound (A : Pattern r I E) (p : Fin r → Law V)
    (R : (Fin r → V) → Prop) (hA : 0 < count A) :
    density p R ^ count A ≤ (prior p).mass (fits A R) := by
  rcases ((block p).mass_nonneg R).eq_or_lt with e|e
  · rw [density,← e,zero_pow hA.ne']
    exact Law.mass_nonneg _ _
  exact relation_pos A p R e

omit [DecidableEq I] in
theorem count_pos (hr : 0 < r) (A : Pattern r I E) (e : E) : 0 < count A := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r =>
    rw [count,paths_step,price_push]
    have low : 0 < charge A (paths (earlier A)) (A 0 e) := by
      rw [charge,if_pos (show ∃ f, A 0 f = A 0 e from ⟨e,rfl⟩)]
      exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    exact lt_of_lt_of_le (lt_of_lt_of_le low (single_le_sum
      (f := charge A (paths (earlier A))) (fun _ _ => Nat.zero_le _) (mem_univ _))) (Nat.le_add_right _ _)

/-- The path exponent, with arbitrary finite product laws, isolates,
repeated edge indices, and possibly empty relation and/or pattern. -/
theorem path_bound (hr : 0 < r) (A : Pattern r I E) (p : Fin r → Law V)
    (R : (Fin r → V) → Prop) :
    density p R ^ count A ≤ (prior p).mass (fits A R) := by
  rcases isEmpty_or_nonempty E with empty | inhabited
  · have all (x) : fits A R x := fun e => isEmptyElim e
    simp only [Law.mass,all,if_true,Law.av_const]
    exact pow_le_one₀ (Law.mass_nonneg _ _) (Law.mass_one _ _)
  exact relation_bound A p R (count_pos hr A (Classical.choice inhabited))

end FormalResearch.Discrete.Paths
