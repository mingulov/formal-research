import FormalResearch.Discrete.TightSplice

/-!
# Reduced additive constant

The full opening costs at most 2^r D. On the continuation, splicing
charges at most (r−1) times a *smaller* deficit, at most 2^(r−2) D.
The exponent at length r(m+2) is therefore at most
r*m + (r+3)2^(r−2). This improves the scan-only estimate.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V] {r : ℕ} {w : E → Fin r → V}
variable {s : Finset (Fin r)} {i j : Fin r} {p : Law (E × E)}

theorem expanded_support (g : ∀ a, 0 < p.p a → Synced w s a) (a : E × E)
    (ha : 0 < (expanded w s i j p).p a) : Compatible w a.1 a.2 :=
  (duplicate_synced (i:=i) (duplicate_synced (i:=j) g) a ha).1

theorem spliced_cost [Nonempty E] (hr : 2 ≤ r) (m : ℕ)
    (hi : i.val = 0) (hj : j.val+1 = r) (tail : List (Fin r))
    (list : List.finRange r = i :: tail) (hp : UniformCurrent p)
    (g : ∀ a, 0 < p.p a → Synced w s a) :
    0 < ∑ a, weight w m a ∧
    (expanded w s i j p).H + (m:ℝ)*r*(log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V)) -
      (r-1:ℝ)*(2*log (Fintype.card E)-(refreshed w i j p).H) ≤ log (∑ a, weight w m a) := by
  let e := expanded w s i j p
  have he : ∀ a, 0 < e.p a → Compatible w a.1 a.2 := expanded_support g
  obtain ⟨pos,c⟩ := opening_cost m he
  refine ⟨pos,?_⟩
  cases m with
  | zero =>
    have zero : e.value (closing w) = 0 := by
      refine Eq.trans ?_ (e.av_const 0)
      apply e.av_congr
      intro a ha
      simp [closing,(he a ha).rev]
    rw [rounds,transfer,zero,add_zero] at c
    have le := (stable_relation w).bound (refreshed w i j p)
      ((stable_relation w).update _ hp.hub i)
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have h : (0:ℝ) ≤ r-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ r by omega))
    exact (sub_le_self _ (mul_nonneg h (sub_nonneg.mpr le))).trans c
  | succ m =>
    have v := continuation hr m hi hj tail list hp g
    rw [Nat.cast_succ]
    unfold e at c
    linarith only [c,v]

theorem reduced_log [Nonempty E] [Nonempty V] (hw : Function.Injective w)
    (hr : 2 ≤ r) (m : ℕ) (hi : i.val = 0) (hj : j.val+1 = r)
    (tail : List (Fin r)) (list : List.finRange r = i :: tail) :
    0 < ∑ a, weight w m a ∧
    r*(m+2:ℝ)*log (Fintype.card V) -
      (r*m + (r+3:ℝ)*2^(r-2)) * (r*log (Fintype.card V)-log (Fintype.card E)) ≤
      log (∑ a, weight w m a) := by
  have ij : i ≠ j := by intro e; subst i; omega
  let s := (univ.erase i).erase j
  have ni : i ∉ insert j s := by simp [s,ij]
  have nj : j ∉ s := notMem_erase _ _
  have cs : s.card = r-2 := by
    rw [show s = (univ.erase i).erase j from rfl,card_erase_of_mem (by simp [Ne.symm ij]),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨p,hp,hh,g,c⟩ := partial_cube hw s
  rw [cs,Nat.cast_sub hr,Nat.cast_ofNat] at c
  have gain1 := hub_gain hw hh (fun a ha => (g a ha).2 _ nj)
  have gain2 := current_gain hw (hp.hub (w:=w) (j:=j)) (fun a => after_hub (a:=a) ij
    (fun a ha => (g a ha).2 _ (fun h => ni (mem_insert_of_mem h))))
  have gain : 2*log (Fintype.card E) -
      2^(r-2)*(r*log (Fintype.card V)-log (Fintype.card E)) ≤ (refreshed w i j p).H := by
    unfold refreshed
    linarith only [c,gain1,gain2]
  have v1 := duplicate_entropy hw nj g
  have v2 := duplicate_entropy hw ni (duplicate_synced (i:=j) g)
  rw [cs,Nat.cast_sub hr,Nat.cast_ofNat] at v1
  rw [card_insert_of_notMem nj,cs,Nat.cast_add,Nat.cast_sub hr,Nat.cast_ofNat,Nat.cast_one] at v2
  have opening : 2*r*log (Fintype.card V) -
      4*2^(r-2)*(r*log (Fintype.card V)-log (Fintype.card E)) ≤ (expanded w s i j p).H := by
    unfold expanded
    linarith only [c,v1,v2]
  obtain ⟨pos,h⟩ := spliced_cost hr m hi hj tail list hp g
  have nonneg : (0:ℝ) ≤ r-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ r by omega))
  exact ⟨pos,by linarith only [mul_le_mul_of_nonneg_left gain nonneg,opening,h]⟩

def reducedExponent (r m : ℕ) := r*m + (r+3)*2^(r-2)

theorem reduced_bound [Nonempty E] [Nonempty V] (hw : Function.Injective w)
    (hr : 2 ≤ r) (m : ℕ) :
    ((Fintype.card E:ℝ) / (Fintype.card V:ℝ)^r) ^ reducedExponent r m ≤
      (Fintype.card {u : Fin (m+2) → E // ringOK (Link w) m u} : ℝ) /
        (Fintype.card V:ℝ)^(r*(m+2)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨pos,h⟩ := reduced_log hw hr m (i:=0) (j:=Fin.last (n+1)) rfl rfl _
    List.finRange_succ
  rw [← count hw]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_div pos.ne' (by positivity),Real.log_pow,reducedExponent]
  push_cast at h ⊢
  linarith only [h]

end FormalResearch.Discrete.Tight
