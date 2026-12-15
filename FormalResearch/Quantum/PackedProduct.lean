import FormalResearch.Quantum.PackedDigit

/-!
# Encoded polynomial products

The first degree bound prevents carries between the two powers.\nThe second fixes a finite number of significant digit positions.
-/

namespace FormalResearch.Quantum.Renyi.Lower.Six


def mixed (i j : ℕ × ℤ) := (i.1+j.1,i.2*j.2)

def multWords (l m : Words) := l.flatMap (fun x => m.map (mixed x))

theorem words_product {K : Type} [Semiring K] (f : ℕ × ℤ → K) (l m : Words)
    (t : ∀ i ∈ l, ∀ j ∈ m, f (mixed i j) = f i * f j) :
    ((multWords l m).map f).sum = (l.map f).sum * (m.map f).sum := by
  induction l with
  | nil => simp [multWords]
  | cons i l ih =>
    have e : (m.map (mixed i)).map f = m.map (fun x => f i*f x) := by
      rw [List.map_map]; exact List.map_congr_left (t i List.mem_cons_self)
    change ((m.map (mixed i) ++ multWords l m).map f).sum = _
    rw [List.map_append,List.sum_append,e,List.sum_map_mul_left,ih,List.map_cons,List.sum_cons,add_mul]
    exact fun j h => t j (List.mem_cons_of_mem _ h)

def bounded (r d n : ℕ) (l : Words) := ∀ i ∈ l, i.1%r ≤ d ∧ i.1 ≤ n

noncomputable def axis (r : ℕ) (x y : ℝ) (i : ℕ) := x^(i%r)*y^(i/r)

variable {r d n e k : ℕ} {l m : Words}

theorem mixed_mod (f : bounded r d n l) (g : bounded r e k m)
    (h : d+e < r) (i : ℕ × ℤ) (a : i ∈ l) (j : ℕ × ℤ) (b : j ∈ m) :
    (i.1+j.1)%r = i.1%r+j.1%r ∧ (i.1+j.1)/r = i.1/r+j.1/r := by
  have t := (Nat.add_le_add (f i a).1 (g j b).1).trans_lt h
  rw [Nat.add_mod,Nat.mod_eq_of_lt t,Nat.add_div (by omega : 0 < r),if_neg t.not_ge]
  simp

theorem bounded.mul (f : bounded r d n l) (g : bounded r e k m) (h : d+e < r) :
    bounded r (d+e) (n+k) (multWords l m) := by
  intro p hp
  obtain ⟨i,a,w⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp w
  simp only [mixed,(mixed_mod f g h i a j b).1]
  exact ⟨Nat.add_le_add (f i a).1 (g j b).1,Nat.add_le_add (f i a).2 (g j b).2⟩

theorem code_mul (b : ℤ) (l m : Words) :
    code b (multWords l m) = code b l * code b m := by
  unfold code
  apply words_product
  intro i _ j _
  simp only [mixed,pow_add]
  ring

theorem weightSum_mul (l m : Words) :
    weightSum (multWords l m) = weightSum l * weightSum m := by
  unfold weightSum
  exact words_product _ _ _ (by intro i _ j _; simp only [mixed,abs_mul])

theorem reading_mul (x y : ℝ) (f : bounded r d n l) (g : bounded r e k m) (h : d+e < r) :
    reading (axis r x y) (multWords l m) = reading (axis r x y) l * reading (axis r x y) m := by
  unfold reading
  apply words_product
  intro i a j b
  simp only [mixed,axis,(mixed_mod f g h i a j b).1,(mixed_mod f g h i a j b).2,
    Int.cast_mul,pow_add]
  ring


end FormalResearch.Quantum.Renyi.Lower.Six
