import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carry-free dot products for checked integer Gram certificates

The kernel need only multiply two natural numbers for each matrix cell.
All digits are extracted from natural data. The central coefficient of
the product equals the dot product, *proved* below including the no-carry
bound. No floating point, native decision procedure, or oracle is needed.
-/

namespace FormalResearch.Quantum.Packed

/-- All finite data below are signed integers represented by natural digits. -/
def shift : ℕ := 2^39
def digitBase : ℕ := 2^40
def radix : ℕ := 2^96
def bias : ℕ := 2^19
def scale : ℕ := 2^56
def slack : ℕ := 2^54
def tolerance : ℕ := 2^44

def digit (x i : ℕ) := x / digitBase^i % digitBase
def entry (a : ℕ → ℕ) (i j : ℕ) := a i / (2^20)^j % 2^20

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

def asc (n : ℕ) (x : ℕ → ℕ) := total n fun i => x i * radix^i
def desc (n : ℕ) (x : ℕ → ℕ) := total n fun i => x i * radix^(n-1-i)
def center (n u v : ℕ) := (u*v / radix^(n-1)) % radix
def gram (n : ℕ) (x y : ℕ → ℕ) := center n (asc n x) (desc n y)

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n

def testCell (n margin : ℕ) (a z : ℕ → ℕ) (i j : ℕ) : Bool :=
  let x := digit (z i)
  let y := digit (z j)
  let raw := entry a i j
  let lhs := scale*raw + shift*(total n x + total n y)
  let rhs := scale*bias + gram n x y + n*shift^2 +
    (if i == j then scale*margin + slack else 0)
  (raw == entry a j i) && (lhs ≤ rhs + tolerance) && (rhs ≤ lhs + tolerance)

def check (n margin : ℕ) (a z : ℕ → ℕ) : Bool :=
  allBelow n fun i => allBelow n fun j => testCell n margin a z i j

variable {a b n i j x y k l : ℕ}

theorem total_sum (n : ℕ) (f : ℕ → ℕ) :
    total n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Finset.sum_range_succ,ih]

theorem total_fin (n : ℕ) (f : ℕ → ℕ) :
    total n f = ∑ i : Fin n, f i.val := by
  rw [total_sum,Fin.sum_univ_eq_sum_range]

theorem allBelow_iff (n : ℕ) (f : ℕ → Bool) :
    allBelow n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨p,h⟩ i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with g | g
      · rwa [g]
      · exact p _ g
    · exact fun h => ⟨fun i hi => h i (by omega),h _ (by omega)⟩

/-- Bounded decomposition around digit k; the leading part need not be small. -/
def Around (k x c bound : ℕ) : Prop :=
  ∃ lo hi, lo ≤ bound*radix^(k-1) ∧ c ≤ bound ∧
    x = lo + (c+hi*radix)*radix^k

theorem Around.add {c d : ℕ} (h : Around k x c a) (g : Around k y d b) :
    Around k (x+y) (c+d) (a+b) := by
  obtain ⟨lo,hi,hl,hc,rfl⟩ := h
  obtain ⟨lo',hi',hl',hd,rfl⟩ := g
  refine ⟨lo+lo',hi+hi',?_,Nat.add_le_add hc hd,by ring⟩
  rw [add_mul]
  exact Nat.add_le_add hl hl'

theorem Around.sum (f c : ℕ → ℕ) (h : ∀ i, i < n → Around k (f i) (c i) b) :
    Around k (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, c i) (n*b) := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp,by simp⟩
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.succ_mul]
    exact (ih (fun i hi => h _ (by omega))).add (h n (by omega))

theorem Around.extract {c : ℕ} (h : Around k x c a) (ha : a < radix) (hk : 0 < k) :
    x / radix^k % radix = c := by
  obtain ⟨lo,hi,hl,hc,rfl⟩ := h
  have hp : 0 < radix := by decide
  have small : lo < radix^k := by
    refine hl.trans_lt ((Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos hp)).trans_eq ?_)
    rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hp),Nat.div_eq_of_lt small,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hc.trans_lt ha)]

theorem Around.monomial (h : a ≤ b) (i k : ℕ) :
    Around k (a*radix^i) (if i = k then a else 0) b := by
  rcases lt_trichotomy i k with l | e | g
  · rw [if_neg l.ne]
    refine ⟨_,0,Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < radix)
      (by omega : i ≤ k-1)),Nat.zero_le _,by simp⟩
  · rw [if_pos e,e]
    exact ⟨0,0,Nat.zero_le _,h,by simp⟩
  · rw [if_neg g.ne']
    refine ⟨0,a*radix^(i-(k+1)),Nat.zero_le _,Nat.zero_le _,?_⟩
    rw [zero_add,zero_add,mul_assoc a,← pow_succ,mul_assoc a,← pow_add]
    congr 2
    omega

theorem Around.pair (hj : j < n) (hx : x ≤ digitBase) (hy : y ≤ digitBase) :
    Around (n-1) (x*radix^i * (y*radix^(n-1-j)))
      (if i = j then x*y else 0) (digitBase*digitBase) := by
  rw [mul_mul_mul_comm,← pow_add]
  have h := Around.monomial (Nat.mul_le_mul hx hy) (i+(n-1-j)) (n-1)
  simpa only [show i+(n-1-j) = n-1 ↔ i = j by omega] using h

theorem gram_exact (hn : 2 ≤ n) (hN : n ≤ 144) (x y : ℕ → ℕ)
    (hx : ∀ i, i < n → x i ≤ digitBase) (hy : ∀ i, i < n → y i ≤ digitBase) :
    gram n x y = ∑ i : Fin n, x i.val * y i.val := by
  unfold gram asc desc center
  rw [total_sum,total_sum,Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => x i*y i)]
  have bound : n*(n*(digitBase*digitBase)) < radix :=
    lt_of_le_of_lt (Nat.mul_le_mul hN (Nat.mul_le_mul_right _ hN)) (by decide)
  apply Around.extract _ bound (by omega)
  apply Around.sum
  intro i hi
  rw [Finset.mul_sum]
  have row := Around.sum
    (fun j => x i*radix^i * (y j*radix^(n-1-j)))
    (fun j => if i = j then x i*y j else 0)
    (fun j (hj : j < n) => Around.pair hj (hx _ hi) (hy _ hj))
  rwa [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr hi)] at row

theorem gram_digits (hn : 2 ≤ n) (hN : n ≤ 144) (x y : ℕ) :
    gram n (digit x) (digit y) = ∑ i : Fin n, digit x i.val * digit y i.val :=
  gram_exact hn hN _ _ (fun _ _ => (Nat.mod_lt _ (by decide : 0 < digitBase)).le)
    (fun _ _ => (Nat.mod_lt _ (by decide : 0 < digitBase)).le)


/-- The signed table and signed factor recovered from the digit rows. -/
def signed (a : ℕ → ℕ) (i j : ℕ) : ℤ := (entry a i j : ℤ) - bias
def factor (z : ℕ → ℕ) (i j : ℕ) : ℤ := (digit (z i) j : ℤ) - shift

def shifted (a : ℕ → ℕ) (margin i j : ℕ) : ℤ :=
  signed a i j - if i = j then (margin : ℤ) else 0

def err (n margin : ℕ) (a z : ℕ → ℕ) (i j : ℕ) : ℤ :=
  (scale : ℤ) * shifted a margin i j -
    (∑ k : Fin n, factor z i k * factor z j k) -
    if i = j then (slack : ℤ) else 0

theorem signed_gram (hn : 2 ≤ n) (hN : n ≤ 144) (z : ℕ → ℕ) (i j : ℕ) :
    (∑ k : Fin n, factor z i k * factor z j k) =
      (gram n (digit (z i)) (digit (z j)) : ℤ) -
      shift*((total n (digit (z i)) : ℤ) + total n (digit (z j))) + n*(shift:ℤ)^2 := by
  rw [gram_digits hn hN,total_fin,total_fin]
  simp only [Nat.cast_sum,Nat.cast_mul]
  have term (k : Fin n) : factor z i k * factor z j k =
      (digit (z i) k : ℤ)*digit (z j) k -
      shift*((digit (z i) k : ℤ) + digit (z j) k) + (shift:ℤ)^2 := by
    unfold factor
    ring
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem check_cell {a z : ℕ → ℕ} {m : ℕ} (h : check n m a z = true)
    (hi : i < n) (hj : j < n) : testCell n m a z i j = true :=
  (allBelow_iff n _).mp ((allBelow_iff n _).mp h i hi) j hj

theorem check_symmetric {a z : ℕ → ℕ} {m : ℕ} (h : check n m a z = true)
    (hi : i < n) (hj : j < n) : signed a i j = signed a j i := by
  have pair := check_cell h hi hj
  simp only [testCell,Bool.and_eq_true,beq_iff_eq] at pair
  unfold signed
  rw [pair.1.1]

theorem check_error {a z : ℕ → ℕ} {m : ℕ} (h : check n m a z = true)
    (hn : 2 ≤ n) (hN : n ≤ 144) (hi : i < n) (hj : j < n) :
    -(tolerance:ℤ) ≤ err n m a z i j ∧ err n m a z i j ≤ tolerance := by
  have pair := check_cell h hi hj
  simp only [testCell,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at pair
  have left := (Int.ofNat_le.mpr pair.1.2)
  have right := (Int.ofNat_le.mpr pair.2)
  unfold err shifted signed
  rw [signed_gram hn hN]
  by_cases e : i = j <;> simp only [e,if_true,if_false] at left right ⊢ <;>
    push_cast at left right <;> constructor <;> linarith


end FormalResearch.Quantum.Packed
