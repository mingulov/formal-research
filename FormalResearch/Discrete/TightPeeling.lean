import FormalResearch.Discrete.TightCells

/-!
# An entropy inequality for repeated scans

At each stage, bracket the first and last occurrence of a letter
maximizing the current (unconditional) entropy drop. The word inside
the brackets is again a cyclic scan minus one boundary letter.
All outside fills together with the bracket pair cost at most r times
the chosen drop. No independence or mixing-rate assumption is used.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {ι α : Type} [Fintype α] {β : ι → Type} [∀ i, Fintype (β i)]

def rounds (s : List ι) : ℕ → List ι
  | 0 => []
  | n+1 => s ++ rounds s n

def pattern (s t : List ι) (m : ℕ) := rounds (s++t) m ++ s

theorem rounds_snoc (s : List ι) (m : ℕ) : rounds s (m+1) = rounds s m ++ s := by
  induction m with
  | zero => simp [rounds]
  | succ m ih => rw [rounds,ih,← List.append_assoc,← rounds,ih]

theorem rounds_add (s : List ι) (m n : ℕ) :
    rounds s (m+n) = rounds s m ++ rounds s n := by
  induction m with
  | zero => simp [rounds]
  | succ m ih => rw [Nat.succ_add,rounds,ih,rounds,List.append_assoc]

theorem rounds_length (s : List ι) (m : ℕ) : (rounds s m).length = m*s.length := by
  induction m with
  | zero => simp [rounds]
  | succ m ih => rw [rounds,List.length_append,ih,Nat.succ_mul,add_comm]

theorem peel_pattern (L R t : List ι) (i : ι) (m : ℕ) :
    pattern (L ++ i :: R) t (m+1) =
      L ++ i :: (pattern (R ++ t ++ L) [i] m ++ i :: R) := by
  induction m with
  | zero => simp [pattern,rounds,List.append_assoc]
  | succ m ih =>
    have step (s v : List ι) (j : ℕ) :
        pattern s v (j+1) = s ++ v ++ pattern s v j := by
      rw [pattern,rounds,List.append_assoc,pattern]
    rw [step _ _ (m+1),ih,step (R ++ t ++ L) [i] m]
    simp [List.append_assoc]

def transfer (k : ∀ i, α → β i) : List ι → (α → ℝ) → α → ℝ
  | [], f => f
  | i :: s, f => cell (k i) (transfer k s f)

omit [∀ i, Fintype (β i)] in
theorem transfer_append (k : ∀ i, α → β i) (s t : List ι) (f : α → ℝ) :
    transfer k (s++t) f = transfer k s (transfer k t f) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.cons_append,transfer,ih,transfer]

omit [∀ i, Fintype (β i)] in
theorem transfer_support (k : ∀ i, α → β i) (s : List ι) {p : Law α} {f : α → ℝ}
    (hf : p.Supports f) : p.Supports (transfer k s f) := by
  induction s with
  | nil => exact hf
  | cons i s ih => exact ih.cell p (k i)

def Law.value (p : Law α) (f : α → ℝ) := p.av (fun x => log (f x))

structure Stable (k : ∀ i, α → β i) (ok : Law α → Prop) (b cap : ℝ) : Prop where
  update : ∀ p, ok p → ∀ i, ok (p.mean (k i))
  bound : ∀ p, ok p → p.H ≤ cap
  base : ∀ p, ok p → ∀ i, b ≤ p.av (fun x => log (degree (k i) x))

variable {k : ∀ i, α → β i} {ok : Law α → Prop} {b cap : ℝ}

theorem Stable.exterior (h : Stable k ok b cap) {p : Law α} (hp : ok p)
    (s : List ι) {d : ℝ} (hd : ∀ i ∈ s, p.drop (k i) ≤ d) {f : α → ℝ} (hf : p.Supports f) :
    p.value f + s.length*b - s.length*d ≤ p.value (transfer k s f) := by
  induction s with
  | nil => simp [transfer]
  | cons i s ih =>
    have a := ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
    have v : p.value (transfer k s f) + p.av (fun x => log (degree (k i) x)) - p.drop (k i) ≤
        p.value (transfer k (i::s) f) := p.fill (k i) (transfer_support k s hf)
    rw [List.length_cons,Nat.cast_succ]
    linarith only [a,v,h.base p hp i,hd i List.mem_cons_self]

theorem Stable.peel (h : Stable k ok b cap) {r : ℕ} (hr : 2 ≤ r) (m : ℕ)
    (s t : List ι) (hs : 0 < s.length) (st : s.length + t.length = r)
    {quota : ℕ} (qs : s.length ≤ quota) (qr : r ≤ quota+1)
    {p : Law α} (hp : ok p) {f : α → ℝ} (hf : p.Supports f) :
    p.value f + (pattern s t m).length * b - quota * (cap-p.H) ≤
      p.value (transfer k (pattern s t m) f) := by
  induction m generalizing s t p f with
  | zero =>
    have drop (i : ι) (_ : i ∈ s) : p.drop (k i) ≤ cap - p.H :=
      sub_le_sub (h.bound _ (h.update _ hp i)) le_rfl
    have e : (s.length:ℝ) ≤ quota := by exact_mod_cast qs
    simp only [pattern,rounds,List.nil_append]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right e
      (sub_nonneg.mpr (h.bound p hp))) _).trans (h.exterior hp s drop hf)
  | succ m ih =>
    obtain ⟨j,hj⟩ := s.exists_mem_of_ne_nil (by intro e; simp [e] at hs)
    obtain ⟨i,hi,maximal⟩ := exists_max_image s.toFinset (fun i => p.drop (k i))
      ⟨j,List.mem_toFinset.mpr hj⟩
    obtain ⟨L,R,eq⟩ := List.append_of_mem (List.mem_toFinset.mp hi)
    subst s
    let core := pattern (R++t++L) [i] m
    let right := transfer k R f
    let pivot := cell (k i) right
    let inner := transfer k core pivot
    let left := cell (k i) inner
    let d := p.drop (k i)
    let p' := p.mean (k i)
    have hR : p.Supports right := transfer_support k R hf
    have hPivot : p'.Supports pivot := p.mean_support (k i) hR
    have hInner : p'.Supports inner := transfer_support k core hPivot
    have hLeft : p.Supports left :=
      ((transfer_support k core (hR.cell p (k i))).cell p (k i))
    have rightCost : p.value f + R.length*b - R.length*d ≤ p.value right :=
      h.exterior hp R (fun j hj => maximal j (List.mem_toFinset.mpr
        (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem i hj))))) hf
    have closeCost : p.value right + b - d ≤ p'.value pivot :=
      (sub_le_sub (add_le_add le_rfl (h.base p hp i)) le_rfl).trans
        (p.backward (k i) hR)
    have coreCost : p'.value pivot + core.length*b - quota*(cap-p'.H) ≤ p'.value inner := by
      apply ih (R++t++L) [i] _ _ _ (h.update _ hp i) hPivot
      · simp only [List.length_append,List.length_cons] at st ⊢
        omega
      · simp only [List.length_append,List.length_cons,List.length_nil] at st ⊢
        omega
      · simp only [List.length_append,List.length_cons] at st ⊢
        omega
    have openCost : p'.value inner + b ≤ p.value left :=
      (add_le_add le_rfl (h.base p hp i)).trans (p.forward (k i) hInner)
    have leftCost : p.value left + L.length*b - L.length*d ≤ p.value (transfer k L left) :=
      h.exterior hp L (fun j hj => maximal j (List.mem_toFinset.mpr
        (List.mem_append.mpr (Or.inl hj)))) hLeft
    have len : (L.length:ℝ)+R.length+1 ≤ quota := by
      simp only [List.length_append,List.length_cons] at qs
      exact_mod_cast (show L.length+R.length+1 ≤ quota by omega)
    have cost := mul_le_mul_of_nonneg_right len (p.drop_nonneg (k i))
    rw [peel_pattern,transfer_append,transfer,transfer_append,transfer]
    change p.value f + ((L ++ i :: (core ++ i :: R)).length:ℝ)*b - quota*(cap-p.H) ≤
      p.value (transfer k L left)
    simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_succ]
    have balance : (quota:ℝ)*(cap-p.H) = quota*(cap-p'.H) + quota*d := by
      unfold d p' Law.drop
      ring
    change ((L.length:ℝ)+R.length+1)*d ≤ (quota:ℝ)*d at cost
    linarith only [rightCost,closeCost,coreCost,openCost,leftCost,cost,balance]

theorem Stable.cyclic (h : Stable k ok b cap) (s : List ι) (hr : 2 ≤ s.length) (m : ℕ)
    {p : Law α} (hp : ok p) {f : α → ℝ} (hf : p.Supports f) :
    p.value f + m*s.length*b - s.length*(cap-p.H) ≤ p.value (transfer k (rounds s m) f) := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,rounds,transfer]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h.bound p hp)))
  | succ m =>
    have v := h.peel hr m s [] (by omega) (by simp) le_rfl (by omega) hp hf
    rw [pattern,List.append_nil,← rounds_snoc,rounds_length,Nat.cast_mul] at v
    exact v

end FormalResearch.Discrete.Tight
