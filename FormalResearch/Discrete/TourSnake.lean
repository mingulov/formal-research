import FormalResearch.Discrete.TourLift

/-!
# A two-level tour with two crossings per seam

Write r=n+2 and s=q+1. Travel through the s columns on row zero,
then take one cheap move and snake back through the remaining rows.
The final sign may be selected freely when the cheap order is two.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

variable {H K : AddSubgroup G} {r s : ℕ} {a b : G} {c : Metric G}

def zig (n : ℕ) (a b e : G) : ℕ → List G
  | 0 => List.replicate n a ++ [e]
  | q+1 => List.replicate n a ++ (-b)::zig n (-a) b e q

theorem zig_size (n q : ℕ) (a b e : G) :
    (zig n a b e q).length = (q+1)*(n+1) := by
  induction q generalizing a with
  | zero => simp [zig]
  | succ q ih =>
    rw [zig,List.length_append,List.length_replicate,List.length_cons,ih]
    ring

theorem zig_cost (sym : c.Symmetric) (n q : ℕ) (a b e : G) :
    cost c (zig n a b e q) = ((q:ℝ)+1)*n*c.w a + c.w e + q*c.w b := by
  induction q generalizing a with
  | zero => simp [zig,cost_append,cost_repeat,cost_singleton]
  | succ q ih =>
    rw [zig,cost_append,cost_repeat,cost_cons,ih,sym,sym,Nat.cast_succ]
    ring

theorem zig_sum (n q : ℕ) (a b e : G) :
    (zig n a b e q).sum = e - q • b + (if Even q then n • a else 0) := by
  induction q generalizing a with
  | zero => simp [zig,List.sum_replicate,add_comm]
  | succ q ih =>
    rw [zig,List.sum_append,List.sum_replicate,List.sum_cons,ih,succ_nsmul,smul_neg]
    simp only [Nat.even_add_one]
    by_cases h : Even q <;> simp only [h,not_true_eq_false,not_false_eq_true,
      if_false,if_true] <;> abel

theorem zig_hits (H : AddSubgroup G) (n q : ℕ) (a b e : G)
    {j k : ℕ} (hj : j ≤ q) (hk : k ≤ n) :
    Hits H (zig n a b e q) (-(j • b) + k • a) := by
  induction q generalizing a j k with
  | zero =>
    have : j = 0 := by omega
    rw [this,zero_smul,neg_zero,zero_add,zig]
    exact hits_repeat H a e [] hk
  | succ q ih =>
    rw [zig]
    cases j with
    | zero =>
      rw [zero_smul,neg_zero,zero_add]
      exact hits_repeat _ _ _ _ hk
    | succ j =>
      apply (hits_append _ _ _ _).mpr
      right
      rw [Hits,List.sum_replicate]
      right
      have eq : n • a = (n-k) • a + k • a := by
        rw [← add_smul,Nat.sub_add_cancel hk]
      rw [show -((j+1) • b) + k • a - n • a - -b =
          -(j • b) + (n-k) • (-a) by rw [eq,succ_nsmul,smul_neg]; abel]
      exact ih (-a) (by omega) (by omega)

def snake (n q : ℕ) (a b : G) : List G :=
  List.replicate q b ++ a :: zig n a b (if Even q ∧ n ≠ 0 then a else -a) q

theorem snake_size (n q : ℕ) (a b : G) :
    (snake n q a b).length = (n+2)*(q+1) := by
  unfold snake
  rw [List.length_append,List.length_replicate,List.length_cons,zig_size]
  ring

theorem snake_cost (sym : c.Symmetric) (n q : ℕ) (a b : G) :
    cost c (snake n q a b) = ((q:ℝ)+1)*n*c.w a + 2*c.w a + 2*q*c.w b := by
  unfold snake
  rw [cost_append,cost_repeat,cost_cons,zig_cost sym]
  split
  · ring
  · rw [sym a]
    ring

theorem snake_sum (n q : ℕ) (a b : G) :
    (snake n q a b).sum = if Even q ∧ n ≠ 0 then (n+2) • a else 0 := by
  unfold snake
  rw [List.sum_append,List.sum_replicate,List.sum_cons,zig_sum,succ_nsmul,succ_nsmul]
  by_cases hn : n = 0
  · subst n
    simp
    abel
  by_cases h : Even q <;> simp only [h,hn,ne_eq,not_false_eq_true,true_and,
    false_and,if_false,if_true] <;> abel

theorem snake_spans {n q : ℕ} (lo : Extension H K a (n+2))
    (hi : Extension K ⊤ b (q+1)) : Spans H (snake n q a b) := by
  intro x
  obtain ⟨j,hj,h⟩ := hi.span x (by trivial)
  obtain ⟨k,hk,h'⟩ := lo.span _ h
  have hh : x-(j • b+k • a) ∈ H := by rwa [sub_add_eq_sub_sub]
  apply (hits_congr _ hh).mpr
  unfold snake
  cases k with
  | zero =>
    rw [zero_smul,add_zero]
    exact hits_repeat _ _ _ _ (by omega)
  | succ k =>
    rw [hits_append]
    right
    rw [Hits,List.sum_replicate]
    right
    have eq : q • b = (q-j) • b + j • b := by
      rw [← add_smul,Nat.sub_add_cancel (by omega)]
    rw [show j • b+(k+1) • a-q • b-a = -((q-j) • b)+k • a by
      rw [eq,succ_nsmul]; abel]
    exact zig_hits _ _ _ _ _ _ (by omega) (by omega)

theorem two_level_snake (lo : Extension H K a r) (hi : Extension K ⊤ b s)
    (sym : c.Symmetric) :
    ∃ t, Cycle H t ∧
      cost c t = inc c K r a + (s:ℝ)*c.w b + ((s:ℝ)-2)*(c.w b - c.w a) ∧
      (Even s ∨ r = 2 → Balanced H t) := by
  have hr := lo.two
  have hs := hi.two
  obtain ⟨n,rfl⟩ : ∃ n, r = n+2 := ⟨r-2,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, s = q+1 := ⟨s-1,by omega⟩
  have idx : K.index = q+1 := by simpa [AddSubgroup.index_top] using hi.factor
  have tour : Cycle H (snake n q a b) := by
    refine ⟨by rw [snake_size,lo.factor,idx],snake_spans lo hi,?_⟩
    rw [snake_sum]
    split
    · exact lo.turns
    · exact H.zero_mem
  refine ⟨_,tour,?_,?_⟩
  · unfold inc
    rw [snake_cost sym,idx]
    push_cast
    ring
  intro he
  refine ⟨tour,?_⟩
  rw [snake_sum,if_neg]
  intro h
  rcases he with e|e
  · exact (Nat.even_add_one.mp e) h.1
  · exact h.2 (by omega)


end FormalResearch.Discrete.AbelianTSP
