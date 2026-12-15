import FormalResearch.Quantum.SixLens

/-!
# Bounded expression evaluation at the two lifted arguments

A size and a first-order error budget propagate through integer
polynomials, without assuming independent signs of any errors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


structure Paint where
  tile : Tile
  size : ℕ
  gap : ℕ

def Paint.add (a b : Paint) : Paint :=
  ⟨a.tile+b.tile,a.size+b.size,a.gap+b.gap⟩

def Paint.mul (a b : Paint) : Paint :=
  ⟨a.tile*b.tile,a.size*b.size,a.gap*b.size+a.size*b.gap⟩

def Paint.scale (a : Paint) (n : ℤ) : Paint :=
  ⟨tileInt n*a.tile,n.natAbs*a.size,n.natAbs*a.gap⟩

def Lens.readAt (l : Lens) (a : Tile) := val l.x l.y a

structure Covers (l : Lens) (s u : ℝ) (a : Paint) : Prop where
  pos : 0 < s
  bounded : |u| ≤ a.size
  model : |l.readAt a.tile| ≤ (a.size:ℝ)*s
  error : |l.readAt a.tile - s*u| ≤ (a.gap:ℝ)*s*l.budget

variable {l : Lens} {s t u v : ℝ} {a b : Paint}

theorem Covers.add (f : Covers l s u a) (g : Covers l s v b) :
    Covers l s (u+v) (a.add b) := by
  obtain ⟨p,h,j,e⟩ := f
  obtain ⟨_,i,k,r⟩ := g
  refine ⟨p,?_,?_,?_⟩
  · simp only [Paint.add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add h i)
  · change |l.readAt a.tile+l.readAt b.tile| ≤ ((a.size+b.size:ℕ):ℝ)*s
    rw [Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add j k)
  · change |l.readAt a.tile+l.readAt b.tile-s*(u+v)| ≤ ((a.gap+b.gap:ℕ):ℝ)*s*l.budget
    rw [Nat.cast_add,add_mul,add_mul,show l.readAt a.tile + l.readAt b.tile - s*(u+v) =
      (l.readAt a.tile-s*u)+(l.readAt b.tile-s*v) by ring]
    exact (abs_add_le _ _).trans (add_le_add e r)

theorem Covers.mul (f : Covers l s u a) (g : Covers l t v b) :
    Covers l (s*t) (u*v) (a.mul b) := by
  obtain ⟨p,h,j,e⟩ := f
  obtain ⟨q,i,k,r⟩ := g
  refine ⟨mul_pos p q,?_,?_,?_⟩
  · simp only [Paint.mul,Nat.cast_mul,abs_mul]
    exact mul_le_mul h i (abs_nonneg _) (by positivity)
  · change |l.readAt a.tile*l.readAt b.tile| ≤ ((a.size*b.size:ℕ):ℝ)*(s*t)
    rw [abs_mul,Nat.cast_mul,mul_mul_mul_comm]
    exact mul_le_mul j k (abs_nonneg _) (by positivity)
  · change |l.readAt a.tile*l.readAt b.tile-s*t*(u*v)| ≤
      ((a.gap*b.size+a.size*b.gap:ℕ):ℝ)*(s*t)*l.budget
    have H := mul_le_mul e k (abs_nonneg _) (by have := l.budget_pos; positivity)
    have J := mul_le_mul (mul_le_mul_of_nonneg_left h p.le) r
      (abs_nonneg _) (by positivity)
    rw [← abs_of_pos p,← abs_mul,← abs_mul,abs_of_pos p] at J
    rw [← abs_mul] at H
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      show l.readAt a.tile*l.readAt b.tile - s*t*(u*v) =
        (l.readAt a.tile-s*u)*l.readAt b.tile + s*u*(l.readAt b.tile-t*v) by ring]
    apply (abs_add_le _ _).trans
    linarith only [H,J]

theorem Covers.scale (f : Covers l s u a) (n : ℤ) :
    Covers l s (n*u) (a.scale n) := by
  obtain ⟨p,h,j,e⟩ := f
  refine ⟨p,?_,?_,?_⟩
  · simp only [Paint.scale,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · change |(n:ℝ)*l.readAt a.tile| ≤ ((n.natAbs*a.size:ℕ):ℝ)*s
    rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left j (abs_nonneg _)
  · change |(n:ℝ)*l.readAt a.tile-s*(n*u)| ≤ ((n.natAbs*a.gap:ℕ):ℝ)*s*l.budget
    rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,mul_left_comm s,← mul_sub,abs_mul,mul_assoc,mul_assoc,← mul_assoc (a.gap:ℝ)]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg _)


end FormalResearch.Quantum.Renyi.Lower.Six
