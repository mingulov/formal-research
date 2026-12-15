import FormalResearch.Discrete.TightRefresh

/-!
# Splicing the full opening to a smaller entropy deficit

At the opening use a full cube. For the continuation's expected log
weight one may remove the last two duplications exactly. Refresh the
hub coordinate for free, then take the first current step genuinely;
there remain rounds with a single boundary letter missing.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V] {r : ℕ} {w : E → Fin r → V}
variable {s : Finset (Fin r)} {i j : Fin r} {p : Law (E × E)}

def expanded (w : E → Fin r → V) (s : Finset (Fin r)) (i j : Fin r) (p : Law (E × E)) :=
  duplicate w (insert j s) i (duplicate w s j p)

def refreshed (w : E → Fin r → V) (i j : Fin r) (p : Law (E × E)) :=
  (p.mean (hubKey w j)).mean (key w i)

theorem splice (hi : i.val = 0) (hj : j.val+1 = r) (g : ∀ a, 0 < p.p a → Synced w s a)
    (L : List (Fin r)) :
    (expanded w s i j p).value (transfer (key w) (i::L) (closing w)) =
      (p.mean (hubKey w j)).value (transfer (key w) (i::L) (closing w)) := by
  let f := fun a => log (transfer (key w) (i::L) (closing w) a)
  have h : ∀ a b, hubKey w j a = hubKey w j b → f a = f b :=
    fun a b e => congrArg log (transfer_hub hi hj (i::L) a b e)
  have d : ∀ a b, key w i a = key w i b → f a = f b :=
    fun _ _ e => congrArg log (cell_eq _ _ e)
  change (duplicate w (insert j s) i (duplicate w s j p)).av f = (p.mean (hubKey w j)).av f
  rw [duplicate_right (duplicate_synced g) d,duplicate_left g h,p.mean_fixed _ _ h]

theorem remove_first {ι : Type} (i : ι) (tail : List ι) (m : ℕ) :
    rounds (i::tail) (m+1) = i :: pattern tail [i] m := by
  induction m with
  | zero => simp [pattern,rounds]
  | succ m ih =>
    rw [rounds,ih]
    simp [pattern,rounds,List.append_assoc]

theorem continuation [Nonempty E] (hr : 2 ≤ r) (m : ℕ)
    (hi : i.val = 0) (hj : j.val+1 = r) (tail : List (Fin r))
    (list : List.finRange r = i :: tail) (hp : UniformCurrent p)
    (g : ∀ a, 0 < p.p a → Synced w s a) :
    ((m:ℝ)+1)*r*(log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V)) -
      (r-1:ℝ)*(2*log (Fintype.card E)-(refreshed w i j p).H) ≤
      (expanded w s i j p).value (transfer (key w) (rounds (List.finRange r) (m+1)) (closing w)) := by
  let b := log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V)
  let t := p.mean (hubKey w j)
  let q := refreshed w i j p
  let L := pattern tail [i] m
  let f := transfer (key w) L (closing w)
  have u := stable_relation w
  have ht : UniformCurrent t := hp.hub
  have hq : UniformCurrent q := u.update t ht i
  have c : ∀ a, 0 < q.p a → closing w a = 1 :=
    refresh_close hi hj (fun a ha => (g a ha).1)
  have hc : q.Supports (closing w) := by
    refine ⟨fun a => by unfold closing; split <;> simp,?_⟩
    exact fun a ha => by rw [c a ha]; exact zero_lt_one
  have hz : q.value (closing w) = 0 := by
    refine Eq.trans ?_ (q.av_const 0)
    apply q.av_congr
    intro a ha
    rw [c _ ha,Real.log_one]
  have len := congrArg List.length list
  rw [List.length_finRange,List.length_cons] at len
  have scan : (L.length:ℝ)*b - (r-1:ℝ)*(2*log (Fintype.card E)-q.H) ≤ q.value f := by
    have e := u.peel hr m tail [i] (by omega) (by simp [len]) (quota:=r-1)
      (by omega) (by omega) hq hc
    rw [hz,zero_add,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at e
    exact e
  have start : q.value f + b ≤ t.value (cell (key w i) f) :=
    (add_le_add le_rfl (u.base t ht i)).trans
      (t.forward (key w i) (transfer_support (key w) L hc))
  have size := congrArg List.length (remove_first i tail m)
  rw [rounds_length,← list,List.length_finRange,List.length_cons] at size
  have v : ((m:ℝ)+1)*r = L.length+1 := by exact_mod_cast size
  rw [list,remove_first,splice hi hj g,transfer]
  change ((m:ℝ)+1)*r*b - (r-1:ℝ)*(2*log (Fintype.card E)-q.H) ≤ t.value (cell (key w i) f)
  rw [v]
  linarith only [start,scan]

end FormalResearch.Discrete.Tight
