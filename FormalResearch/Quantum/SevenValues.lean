import FormalResearch.Quantum.SevenEngine

/-!
# Exact meaning of the encoded terms

The scaling by 9·10^17 comes from two factors of 3000 and
the common denominator of 10^11 for the control nets.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


theorem rise_real (l : Lens) : riseSignal.real l = 15*ratio l.k l.s := by
  simp only [riseSignal,Ink.real_add,Ink.real_sub,Ink.real_coeff,inkR_real,liftAt,cap,tip]
  push_cast
  ring

theorem fall_real (l : Lens) : fallSignal.real l = 15*ratio l.k l.s*l.s := by
  simp only [fallSignal,Ink.real_add,Ink.real_sub,Ink.real_coeff,inkR_real,
    rise_real,liftAt,cap,tip]
  push_cast
  ring

theorem tilt_real (l : Lens) : tilt.real l = 540*wedge l.t l.v l.k l.s := by
  simp only [tilt,Ink.real_add,Ink.real_sub,Ink.real_coeff,Ink.real_mix,rise_real,
    fall_real,inkL_real,inkR_real,liftAt,wedge,wedge_numerator,kernel]
  push_cast
  have f := l.fst.ratio_pos
  field_simp
  ring

theorem big_real (z : Ink paired) (l : Lens) :
    (big z).real l = 900000000000000000*z.real l := by
  rw [big,Ink.real_coeff,Ink.real_mix,flat_real]
  norm_num

theorem leftTax_real (l : Lens) (x : Rod) : (leftTax x).real l = 900000000000000000*tax x.out l.t := by
  simp only [leftTax,big_real,Ink.real_mix,Ink.real_add,Ink.real_coeff,inkL_real,
    inkR_real,liftAt,tax,Rod.out]
  push_cast
  ring

theorem rightTax_real (l : Lens) (x : Rod) : (rightTax x).real l = 900000000000000000*tax x.out l.k := by
  simp only [rightTax,big_real,Ink.real_mix,Ink.real_add,Ink.real_coeff,inkL_real,
    inkR_real,liftAt,tax,Rod.out]
  push_cast
  ring

theorem cornerTax_real (l : Lens) :
    cornerTax.real l = 900000000000000000*tax (cap l.k l.s) l.t := by
  simp only [cornerTax,big_real,Ink.real_mix,Ink.real_add,Ink.real_coeff,inkL_real,
    inkR_real,liftAt,tax]
  push_cast
  ring

theorem leftInk (l : Lens) (x : Rod) (i : Row) :
    (channels (inkL 0) (inkL 2) x i).real l = 3000*probe l.v x.out i :=
  channels_real rfl x i
theorem rightInk (l : Lens) (x : Rod) (i : Row) :
    (channels (inkR 0) (inkR 2) x i).real l = 3000*probe l.s x.out i :=
  channels_real rfl x i
theorem leftStraight (l : Lens) (x : Rod) (i : Row) :
    (channels (inkL 0) (inkL 1) x i).real l = 3000*probe l.t x.out i :=
  channels_real rfl x i
theorem rightStraight (l : Lens) (x : Rod) (i : Row) :
    (channels (inkR 0) (inkR 1) x i).real l = 3000*probe l.k x.out i :=
  channels_real rfl x i

theorem row_real (l : Lens) (y : Rod) :
    (marginRow y).real l =
    900000000000000000*(tax y.out l.t - lowSide l (cap l.t l.v) y.out) := by
  rw [marginRow,Ink.real_sub,leftTax_real,multiplex_real (left_cap_real l) (rightInk l y)]
  unfold lowSide mesh
  ring

theorem column_real (l : Lens) (x : Rod) :
    (marginColumn x).real l =
    900000000000000000*(tax x.out l.k - lowSide l x.out (cap l.k l.s)) := by
  rw [marginColumn,Ink.real_sub,rightTax_real,multiplex_real (leftInk l x) (right_cap_real l)]
  unfold lowSide mesh
  ring

theorem corner_real (l : Lens) :
    marginCorner.real l =
    900000000000000000*(tax (cap l.k l.s) l.t - lowSide l (cap l.t l.v) (cap l.k l.s)) := by
  rw [marginCorner,Ink.real_sub,cornerTax_real,multiplex_real (left_cap_real l) (right_cap_real l)]
  unfold lowSide mesh
  ring


end FormalResearch.Quantum.Renyi.Lower.Seven
