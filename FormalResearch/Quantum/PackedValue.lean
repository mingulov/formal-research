import FormalResearch.Quantum.PackedProduct

/-!
# A sound two-variable sign test

Packing is just a small evaluation at integer powers of the base.\nThe full coefficient list is never generated during reduction.
-/

namespace FormalResearch.Quantum.Renyi.Lower.Six


structure Packed where
  digits : ℤ
  size : ℤ
  degree : ℕ
  top : ℕ

def lit (i : ℤ) : Packed := ⟨i,|i|,0,0⟩
def atomX (b : ℤ) : Packed := ⟨b,1,1,1⟩
def atomY (b : ℤ) (r : ℕ) : Packed := ⟨b^r,1,0,r⟩
def Packed.add (p q : Packed) : Packed :=
  ⟨p.digits+q.digits,p.size+q.size,max p.degree q.degree,max p.top q.top⟩
def Packed.mul (p q : Packed) : Packed :=
  ⟨p.digits*q.digits,p.size*q.size,p.degree+q.degree,p.top+q.top⟩

def Fits (b : ℤ) (r : ℕ) (x y : ℝ) (p : Packed) (a : ℝ) : Prop :=
  p.degree < r → ∃ l : Words, bounded r p.degree p.top l ∧
    code b l = p.digits ∧ weightSum l = p.size ∧ reading (axis r x y) l = a

def Packed.check (b : ℤ) (r : ℕ) (p : Packed) : Bool :=
  decide (p.degree < r) && decide (2*p.size < b) && nested b (p.top+1) p.digits

variable {b : ℤ} {r : ℕ} {x y u v : ℝ} {p q : Packed}

theorem fits_lit (i : ℤ) : Fits b r x y (lit i) (i : ℝ) := by
  intro _
  exact ⟨[(0,i)],by simp [bounded,lit],by simp [code,lit],by simp [weightSum,lit],
    by simp [reading,axis]⟩

theorem fits_x : Fits b r x y (atomX b) x := by
  intro e
  change 1 < r at e
  exact ⟨[(1,1)],by simp [bounded,atomX,Nat.mod_eq_of_lt e],by simp [code,atomX],
    by simp [weightSum,atomX],by simp [reading,axis,Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]⟩

theorem fits_y : Fits b r x y (atomY b r) y := by
  intro e
  change 0 < r at e
  exact ⟨[(r,1)],by simp [bounded,atomY],by simp [code,atomY],by simp [weightSum,atomY],
    by simp [reading,axis,Nat.div_self e]⟩

theorem Fits.add (f : Fits b r x y p u) (g : Fits b r x y q v) :
    Fits b r x y (p.add q) (u+v) := by
  intro h
  change max p.degree q.degree < r at h
  obtain ⟨l,a,c,w,e⟩ := f (max_lt_iff.mp h).1
  obtain ⟨m,d,k,z,t⟩ := g (max_lt_iff.mp h).2
  refine ⟨l++m,?_,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with b|b
    · exact ⟨(a j b).1.trans (le_max_left _ _),(a j b).2.trans (le_max_left _ _)⟩
    · exact ⟨(d j b).1.trans (le_max_right _ _),(d j b).2.trans (le_max_right _ _)⟩
  · simp [code,Packed.add] at c k ⊢
    rw [c,k]
  · simp [weightSum,Packed.add] at w z ⊢
    rw [w,z]
  · simp [reading] at e t ⊢
    rw [e,t]

theorem Fits.mul (f : Fits b r x y p u) (g : Fits b r x y q v) :
    Fits b r x y (p.mul q) (u*v) := by
  intro h
  change p.degree+q.degree < r at h
  obtain ⟨l,a,c,w,e⟩ := f (by omega)
  obtain ⟨m,d,k,z,t⟩ := g (by omega)
  exact ⟨multWords l m,a.mul d h,by rw [code_mul,c,k]; rfl,by rw [weightSum_mul,w,z]; rfl,
    by rw [reading_mul x y a d h,e,t]⟩

theorem Fits.nonneg (f : Fits b r x y p u) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (test : Packed.check b r p = true) : 0 ≤ u := by
  simp only [Packed.check,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨l,d,c,w,e⟩ := f test.1.1
  rw [← e]
  exact nested_reading hb l (n:=p.top+1) (fun i a => Nat.lt_succ_iff.mpr (d i a).2)
    (by rw [w]; exact test.1.2) (by rw [c]; exact test.2)
    (axis r x y) (by intro i; unfold axis; positivity)


end FormalResearch.Quantum.Renyi.Lower.Six
