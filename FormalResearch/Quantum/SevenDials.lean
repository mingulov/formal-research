import FormalResearch.Quantum.SevenInk

/-!
# Nonnegative quadratic control nets

The six controls multiply p², 2pw, w², 2pq, 2qw, q², respectively.
Here p=1, q=x, w=y before the common normalization.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


structure Dials where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

def Dials.bound (c : Dials) := max (max (max c.a c.b) (max c.c c.d)) (max c.e c.f)

def Dials.value (c : Dials) (l : Lens) : ℝ :=
  c.a+c.b*(2*l.y)+c.c*l.y^2+c.d*(2*l.x)+c.e*(2*l.x*l.y)+c.f*l.x^2

def Dials.real (c : Dials) (l : Lens) := c.value l / l.span^2

def Dials.tile (c : Dials) : Tile :=
  tileInt c.a + tileInt c.b*(2*colY) + tileInt c.c*colY^2 + tileInt c.d*(2*colX) +
    tileInt c.e*(2*colX*colY) + tileInt c.f*colX^2

theorem Dials.value_pos (c : Dials) (l : Lens) : 0 ≤ c.value l := by
  have f := l.hx
  have g := l.hy
  unfold value
  positivity

theorem Dials.nonneg (c : Dials) (l : Lens) : 0 ≤ c.real l :=
  div_nonneg (c.value_pos l) (sq_nonneg _)

theorem Dials.size (c : Dials) (l : Lens) : c.value l ≤ c.bound*l.span^2 := by
  have f := l.hx
  have g := l.hy
  let m := c.bound
  calc
    _ ≤ (m:ℝ)+m*(2*l.y)+m*l.y^2+m*(2*l.x)+m*(2*l.x*l.y)+m*l.x^2 := by
      unfold value
      gcongr <;> unfold m bound <;> omega
    _ = _ := by unfold Lens.span m; ring

theorem Dials.eval (c : Dials) (l : Lens) : l.readAt c.tile = c.value l := by
  simp only [Lens.readAt,tile,value,val_add,val_mul,val_X,val_Y,val_pow,val_int]
  rw [val_num]
  norm_num

def Dials.ink (c : Dials) : Ink blend :=
  ⟨c.real,⟨c.tile,c.bound,0⟩,fun l => by
    have g := pow_pos l.span_pos 2
    refine ⟨g,?_,?_,?_⟩
    · rw [abs_of_nonneg (c.nonneg l)]
      exact (div_le_iff₀ g).mpr (c.size l)
    · rw [c.eval,abs_of_nonneg (c.value_pos l)]
      exact c.size l
    · change |l.readAt c.tile-l.span^2*(c.value l/l.span^2)| ≤ ((0:ℕ):ℝ)*l.span^2*l.budget
      rw [c.eval,mul_div_cancel₀ _ g.ne']
      norm_num⟩

def flat : Ink blend := (Dials.mk 1 1 1 1 1 1).ink

theorem flat_real (l : Lens) : flat.real l = 1 := by
  change (Dials.mk 1 1 1 1 1 1).real l = 1
  unfold Dials.real Dials.value
  rw [div_eq_iff (pow_pos l.span_pos 2).ne']
  norm_num [Lens.span]
  ring


end FormalResearch.Quantum.Renyi.Lower.Seven
