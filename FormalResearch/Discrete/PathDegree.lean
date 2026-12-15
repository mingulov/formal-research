import FormalResearch.Discrete.PathSampler

/-!
# The linear bounded-degree corollary

The load of one edge is the sum of its path weights. At each
extension, bound the weight of a new vertex by the sum of old loads
over its incident edges. No degree restriction is needed in either
outermost part, including when projected tuples coincide.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {r Δ : ℕ} {I E V : Type} [Fintype I] [Fintype E]

def star (A : Pattern r I E) (i : Fin r) (v : I) := univ.filter (fun e => A i e = v)

def Middle (A : Pattern r I E) (Δ : ℕ) :=
  ∀ i, 0 < i.val → i.val + 1 < r → ∀ v, (star A i v).card ≤ Δ

def Internal (A : Pattern r I E) (Δ : ℕ) :=
  ∀ i, i.val + 1 < r → ∀ v, (star A i v).card ≤ Δ

def load (A : Pattern r I E) (e : E) := ∑ i, paths A i (A i e)

def factor (r Δ : ℕ) := 1 + ∑ j ∈ range (r-1), (1+Δ)^j

theorem degree_sum (A : Pattern r I E) (i : Fin r) :
    ∑ v, (star A i v).card = Fintype.card E := by
  simp only [star,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp

omit [Fintype E] in
theorem mem_neighbors (A : Pattern (r+1) I E) (i : Fin r) (u v : I) :
    u ∈ neighbors A v i ↔ ∃ e, A 0 e = v ∧ A i.succ e = u := by
  simp [neighbors]

theorem price_load (A : Pattern (r+1) I E) (v : I) :
    price (paths (earlier A)) (neighbors A v) ≤
      ∑ e ∈ star A 0 v, load (earlier A) e := by
  unfold load price
  rw [sum_comm (s := star A 0 v)]
  apply sum_le_sum
  intro i _
  let f := paths (earlier A) i
  calc
    _ ≤ ∑ u ∈ neighbors A v i, ∑ e ∈ star A 0 v,
          if A i.succ e = u then f u else 0 := by
      apply sum_le_sum
      intro u hu
      obtain ⟨e,he,eq⟩ := (mem_neighbors _ _ _ _).mp hu
      have m : e ∈ star A 0 v := mem_filter.mpr ⟨mem_univ _,he⟩
      simpa only [eq,if_true,f] using single_le_sum (f := fun b =>
        if A i.succ b = u then f u else 0) (fun _ _ => Nat.zero_le _) m
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      have m : A i.succ e ∈ neighbors A v i :=
        (mem_neighbors _ _ _ _).mpr ⟨e,(mem_filter.mp he).2,rfl⟩
      simp [m,f,earlier]

theorem charge_le (A : Pattern (r+1) I E) (v : I) (B : ℕ) (hb : 1 ≤ B)
    (bound : ∀ e, load (earlier A) e ≤ B) :
    charge A (paths (earlier A)) v ≤ (star A 0 v).card * B := by
  unfold charge
  split
  · rename_i h
    obtain ⟨e,he⟩ := h
    have m : e ∈ star A 0 v := mem_filter.mpr ⟨mem_univ _,he⟩
    refine max_le (Nat.mul_pos (card_pos.mpr ⟨e,m⟩) hb) ((price_load A v).trans ?_)
    simpa only [smul_eq_mul] using sum_le_card_nsmul (star A 0 v)
      (load (earlier A)) B fun e _ => bound e
  exact Nat.zero_le _

omit [Fintype E] in
theorem load_step (A : Pattern (r+1) I E) (e : E) :
    load A e = charge A (paths (earlier A)) (A 0 e) + load (earlier A) e := by
  rw [load,paths_step,Fin.sum_univ_succ]
  simp [load,earlier]

theorem load_le (A : Pattern r I E) (hd : Internal A Δ) (e : E) :
    load A e ≤ (1+Δ)^(r-1) := by
  induction r generalizing e with
  | zero => simp [load]
  | succ r ih =>
    rw [load_step]
    cases r with
    | zero =>
      have x : ∃ f, A 0 f = A 0 e := ⟨e,rfl⟩
      simp [load,charge,x,price]
    | succ r =>
      have prev : Internal (earlier A) Δ :=
        fun i hi v => hd i.succ (by simp only [Fin.val_succ]; omega) v
      have old (f : E) : load (earlier A) f ≤ (1+Δ)^r := ih _ prev f
      have d := charge_le A (A 0 e) ((1+Δ)^r) (by exact Nat.one_le_pow _ _ (by omega)) old
      have deg := hd 0 (by simp) (A 0 e)
      refine (Nat.add_le_add (d.trans (Nat.mul_le_mul_right _ deg)) (old e)).trans_eq ?_
      rw [Nat.add_sub_cancel,pow_succ]
      ring

theorem count_le (A : Pattern r I E) (hd : Middle A Δ) :
    count A ≤ Fintype.card E * factor r Δ := by
  induction r with
  | zero => simp [count,price]
  | succ r ih =>
    rw [count,paths_step,price_push]
    have prev : Internal (earlier A) Δ :=
      fun i hi v => hd i.succ (by simp) (by simp only [Fin.val_succ]; omega) v
    let B := (1+Δ)^(r-1)
    have add : ∑ v, charge A (paths (earlier A)) v ≤ Fintype.card E * B := by
      refine (sum_le_sum (fun v _ => charge_le A v B (by unfold B; exact Nat.one_le_pow _ _ (by omega))
        (load_le (earlier A) prev))).trans_eq ?_
      rw [← sum_mul,degree_sum]
    cases r with
    | zero => simpa [B,price,earlier,factor] using add
    | succ r =>
      have tail := ih (earlier A) (fun i _ h => prev i h)
      refine (Nat.add_le_add add tail).trans_eq ?_
      simp only [factor,B,Nat.add_sub_cancel,sum_range_succ]
      ring

variable [DecidableEq I] [Fintype V]

theorem bounded_relations (hr : 0 < r) (A : Pattern r I E) (hd : Middle A Δ)
    (p : Fin r → Law V) (R : (Fin r → V) → Prop) :
    density p R ^ (Fintype.card E * factor r Δ) ≤ (prior p).mass (fits A R) :=
  (pow_le_pow_of_le_one (Law.mass_nonneg _ _) (Law.mass_one _ _) (count_le A hd)).trans
    (path_bound hr A p R)

end FormalResearch.Discrete.Paths
