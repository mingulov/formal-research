import FormalResearch.Quantum.PackedValue

/-!
# Polynomial circuits with a sound sign check

The semantic component evaluates over the reals. The certificate\ncomponent reduces with kernel integer arithmetic alone.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


structure Tile where
  pack : ℤ → ℕ → Packed
  atPoint : ℝ → ℝ → ℝ
  sound : ∀ b r x y, Fits b r x y (pack b r) (atPoint x y)

def tileInt (i : ℤ) : Tile := ⟨fun _ _ => lit i,fun _ _ => i,fun _ _ _ _ => fits_lit i⟩
def colX : Tile := ⟨fun b _ => atomX b,fun x _ => x,fun _ _ _ _ => fits_x⟩
def colY : Tile := ⟨fun b r => atomY b r,fun _ y => y,fun _ _ _ _ => fits_y⟩

instance (n : ℕ) : OfNat Tile n := ⟨tileInt n⟩
instance : Add Tile := ⟨fun p q => ⟨fun b r => (p.pack b r).add (q.pack b r),
  fun x y => p.atPoint x y + q.atPoint x y,
  fun b r x y => (p.sound b r x y).add (q.sound b r x y)⟩⟩
instance : Mul Tile := ⟨fun p q => ⟨fun b r => (p.pack b r).mul (q.pack b r),
  fun x y => p.atPoint x y * q.atPoint x y,
  fun b r x y => (p.sound b r x y).mul (q.sound b r x y)⟩⟩
instance : Neg Tile := ⟨fun p => tileInt (-1) * p⟩
instance : Sub Tile := ⟨fun p q => p + -q⟩
def tilePow (p : Tile) : ℕ → Tile
  | 0 => 1
  | n+1 => tilePow p n * p
instance : Pow Tile ℕ := ⟨tilePow⟩

def val (x y : ℝ) (p : Tile) : ℝ := p.atPoint x y

theorem val_int (x y : ℝ) (n : ℤ) : val x y (tileInt n) = n := rfl
theorem val_X (x y : ℝ) : val x y colX = x := rfl
theorem val_Y (x y : ℝ) : val x y colY = y := rfl
theorem val_num (x y : ℝ) (n : ℕ) : val x y (OfNat.ofNat n) = n := by
  change ((n:ℤ):ℝ) = n
  norm_cast
theorem val_add (x y : ℝ) (p q : Tile) : val x y (p+q) = val x y p + val x y q := rfl
theorem val_mul (x y : ℝ) (p q : Tile) : val x y (p*q) = val x y p * val x y q := rfl
theorem val_sub (x y : ℝ) (p q : Tile) : val x y (p-q) = val x y p - val x y q := by
  change val x y p + ((-1:ℤ):ℝ)*val x y q = _
  push_cast
  ring
theorem val_neg (x y : ℝ) (p : Tile) : val x y (-p) = -val x y p := by
  change ((-1:ℤ):ℝ)*val x y p = _
  push_cast
  ring

theorem val_pow (x y : ℝ) (p : Tile) (n : ℕ) : val x y (p^n) = (val x y p)^n := by
  induction n with
  | zero =>
    change val x y (OfNat.ofNat 1) = _
    rw [val_num]; norm_num
  | succ n ih =>
    change val x y (p^n * p) = _
    rw [val_mul,ih,pow_succ]

def Tile.check (b : ℤ) (r : ℕ) (p : Tile) := (p.pack b r).check b r

theorem Tile.nonneg {b : ℤ} {r : ℕ} {x y : ℝ} {p : Tile}
    (test : p.check b r) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ val x y p := (p.sound b r x y).nonneg hb hx hy test


end FormalResearch.Quantum.Renyi.Lower.Six
