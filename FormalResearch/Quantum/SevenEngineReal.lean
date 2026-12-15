import FormalResearch.Quantum.SevenValues

/-!
# The exact signs being tested

After clearing positive scales the two polynomials are the entries
of V−F and U−G in the ordinary coordinate basis.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


variable {V : Offset → Offset → ℝ} {t v k s : ℝ}

theorem LinearPair.scale_both (f : LinearPair V) (x y : Offset) (a b : ℝ) :
    V (x.scaled a) (y.scaled b) = a*b*V x y := by
  have g : ∀ X : Offset, ∀ r : ℝ, (X.scaled r).add (X.scaled 0) = X.scaled r := by
    intro X r
    simp [Offset.scaled,Offset.add]
  have h := f.left x x (y.scaled b) a 0
  have i := f.right x y y b 0
  rw [g,zero_mul,add_zero] at h i
  rw [h,i,mul_assoc]

theorem LinearPair.change (f : LinearPair V) (p : Pair t v) (k s : ℝ) (x y : Offset) :
    Seven.pin V t v k s x y - V x y =
      (x.c*(tax y t - V (cap t v) y) + y.c*(tax x k - V x (cap k s) -
        wedge t v k s * (spin x).c / 4)) / 16 -
      x.c*y.c*(tax (cap k s) t - V (cap t v) (cap k s))/256 := by
  have g : ∀ X : Offset, X.scaled 1 = X := by intro X; simp [Offset.scaled]
  have d : (spin (cap t v)).c = -ratio t v * 16 := by
    rw [cap,spin_tip _ _ p.ratio_flip]
    rfl
  have e := f.left x (cap t v) (shift y k s) 1 (-x.c/16)
  have h := f.right x y (cap k s) 1 (-y.c/16)
  have m := f.right (cap t v) y (cap k s) 1 (-y.c/16)
  rw [g] at e h m
  rw [Seven.pin,shift,e,shift,h,m,spin_add,spin_scaled]
  simp only [tax,Offset.scaled,Offset.add,d]
  have w := congrArg (fun z => x.c*y.c*z) (p.wedge_balance k s)
  unfold tax at w
  linarith only [w]

theorem Rod.turn_c (x : Rod) : (x.turn.c:ℝ) = 45*(spin x.out).c :=
  congrArg Offset.c x.turn_out

theorem change_real (l : Lens) (x y : Rod) :
    (change x y).real l = lowScale*(baseline l x.out y.out - lowSide l x.out y.out) := by
  rw [baseline,(lowSide_linear l).change l.fst]
  simp only [change,Ink.real_sub,Ink.real_add,Ink.real_coeff,big_real,tilt_real,
    row_real,column_real,corner_real,lowScale]
  push_cast
  rw [x.turn_c]
  simp only [Rod.out]
  ring

theorem low_real (l : Lens) (x y : Rod) :
    (lowPoly x y).real l = lowScale*baseline l x.out y.out := by
  rw [lowPoly,Ink.real_add,Ink.real_coeff,multiplex_real (leftInk l x) (rightInk l y),
    change_real]
  unfold lowScale lowSide mesh
  push_cast
  ring

theorem high_real (l : Lens) (x y : Rod) :
    (highPoly x y).real l = 900000000000000000*highSide l x.out y.out := by
  rw [highPoly,multiplex_real (leftStraight l x) (rightStraight l y)]
  unfold highSide mesh
  ring

theorem loss_real (l : Lens) (x y : Rod) :
    (lossInk x y).real l = highScale*(rotated l x.out y.out - highSide l x.out y.out) := by
  simp only [lossInk,Ink.real_neg,Ink.real_add,Ink.real_coeff,big_real,Ink.real_mix,
    inkL_real,inkR_real,liftAt,tilt_real,low_real,high_real,highScale,lowScale]
  push_cast
  rw [x.dot_out,y.turn_c,x.turn_out,y.turn_out,
    (baseline_margins l).toLinearPair.scale_both,rotated,partner]
  have d : score x.out ((spin y.out).scaled 45) = 45*score x.out (spin y.out) := by
    unfold score; simp only [Offset.scaled]; ring
  rw [d]
  simp only [Rod.out]
  ring


end FormalResearch.Quantum.Renyi.Lower.Seven
