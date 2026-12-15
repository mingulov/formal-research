import FormalResearch.Quantum.SixDials

/-!
# Strict sign test under the full lift uncertainty

The arithmetic checks a single packed integer. A positive
first-order reserve pays for both moving chart errors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def coneBase := 1+colX+colY
def rawScale := chart leftX leftY 0 * chart rightX rightY 0 * coneBase^2

def reserve (a : Ink finished) (n : ℕ) :=
  1000*coneBase*a.paint.tile - (2+colX)*tileInt n*rawScale

def strong (a : Ink finished) (n : ℕ) :=
  decide (a.paint.gap < 1500*n) && (reserve a n).check (2^224) 16

theorem base_value (l : Lens) : val l.x l.y coneBase = l.span := by
  simp only [coneBase,Lens.span,val_add,val_X,val_Y]
  rw [val_num]
  norm_num

theorem scale_value (l : Lens) : val l.x l.y rawScale = finished.factor l := by
  rw [rawScale,val_mul,val_mul,val_pow,base_value]
  rfl

theorem Ink.positive {a : Ink finished} {n : ℕ} (f : strong a n) (l : Lens) :
    0 < a.real l := by
  simp only [strong,Bool.and_eq_true] at f
  obtain ⟨g,h⟩ := f
  have w : (a.paint.gap:ℝ) < 1500*n := by
    exact_mod_cast (of_decide_eq_true g : a.paint.gap < 1500*n)
  have p := Tile.nonneg h (by norm_num) l.hx l.hy.le
  simp only [reserve,val_sub,val_mul,val_add,scale_value,val_int,val_X,base_value] at p
  repeat rw [val_num] at p
  norm_num at p
  have b := finished.pos l
  have r := l.budget_pos
  have e := (abs_le.mp (a.covers l).error).2
  have i := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right w b) r
  have q := congrArg (fun z => z*(n:ℝ)*finished.factor l) l.budget_eq
  apply pos_of_mul_pos_right _ b.le
  apply pos_of_mul_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 1000) l.span_pos).le
  unfold Lens.readAt at e
  have j := mul_lt_mul_of_pos_left (e.trans_lt i)
    (mul_pos (by norm_num : (0:ℝ) < 1000) l.span_pos)
  linarith only [q,p,j]


end FormalResearch.Quantum.Renyi.Lower.Six
