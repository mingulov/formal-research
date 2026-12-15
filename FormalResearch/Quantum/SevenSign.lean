import FormalResearch.Quantum.SevenDials

/-!
# Strict sign test under the full lift uncertainty

The arithmetic checks a single packed integer. A positive
first-order reserve pays for both moving chart errors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


def coneBase := 1+colX+colY
def rawScale := chart leftX leftY 0 * chart rightX rightY 0 * coneBase^2

def charge (low : Bool) : Tile := if low then 2+colX else colX+2*colY-1

def reserve (a : Ink finished) (n : ℕ) (low : Bool) :=
  10000*coneBase*a.paint.tile - charge low*tileInt n*rawScale

def strong (a : Ink finished) (n : ℕ) (low : Bool) :=
  decide (a.paint.gap*3 < 50000*n) && (reserve a n low).check (2^320) 28

theorem charge_value (l : Lens) (low : Bool) : val l.x l.y (charge low) = l.charge low := by
  cases low <;>
    simp only [charge,Lens.charge,Bool.false_eq_true,↓reduceIte,val_add,val_mul,val_sub,val_X,val_Y]
  all_goals
    repeat rw [val_num]
    norm_num

theorem base_value (l : Lens) : val l.x l.y coneBase = l.span := by
  simp only [coneBase,Lens.span,val_add,val_X,val_Y]
  rw [val_num]
  norm_num

theorem scale_value (l : Lens) : val l.x l.y rawScale = finished.factor l := by
  rw [rawScale,val_mul,val_mul,val_pow,base_value]
  rfl

theorem Ink.positive {a : Ink finished} {n : ℕ} {low : Bool} (f : strong a n low) (l : Lens) :
    0 < a.real l := by
  simp only [strong,Bool.and_eq_true] at f
  obtain ⟨g,h⟩ := f
  have w : (a.paint.gap:ℝ)*3 < 50000*n := by
    exact_mod_cast (of_decide_eq_true g : a.paint.gap*3 < 50000*n)
  have p := Tile.nonneg h (by norm_num) l.hx l.hy
  simp only [reserve,val_sub,val_mul,scale_value,val_int,base_value,charge_value] at p
  repeat rw [val_num] at p
  norm_num at p
  have b := finished.pos l
  have e := (abs_le.mp (a.covers l).error).2
  have i := mul_lt_mul_of_pos_right w (l.charge_pos low)
  have k := mul_le_mul_of_nonneg_left (l.allowance_bound low)
    (show (0:ℝ) ≤ a.paint.gap by positivity)
  have q := congrArg (fun z => z*(a.paint.gap:ℝ)) l.budget_eq
  have d : 10000*l.span*a.paint.gap*l.budget < l.charge low*n := by
    linarith only [i,k,q]
  have z := mul_lt_mul_of_pos_right d b
  apply pos_of_mul_pos_right _ b.le
  apply pos_of_mul_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 10000) l.span_pos).le
  unfold Lens.readAt at e
  have j := mul_le_mul_of_nonneg_left e
    (mul_pos (by norm_num : (0:ℝ) < 10000) l.span_pos).le
  linarith only [p,j,z]


end FormalResearch.Quantum.Renyi.Lower.Seven
