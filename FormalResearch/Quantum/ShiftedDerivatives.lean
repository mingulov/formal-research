import FormalResearch.Quantum.EntropyTail

/-!
# Twice differentiating the shifted deficits

The shift is a positive definite Z on the joint side and I on the
second system. The contrast is held fixed. The second derivative uses
the genuine trace entropy; the averaged derivative is justified on
compact subintervals by uniform calculus.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B Z : Sq ι} {s : ℝ}

def shifted (A B Z : Sq ι) (s : ℝ) := deficit (A+s • Z) B

def shiftedSlope (A B Z : Sq ι) (s : ℝ) :=
  (gradient ((A+B)+s • Z) Z + gradient ((A-B)+s • Z) Z)/2 - gradient (A+s • Z) Z

def UniformAvg.shiftedCurv (m : UniformAvg) (A B Z : Sq ι) (s : ℝ) :=
  (m.metric ((A+B)+s • Z) Z + m.metric ((A-B)+s • Z) Z)/2 - m.metric (A+s • Z) Z

omit [Fintype ι] [DecidableEq ι] in
theorem shift_semidef (ha : A.PosSemidef) (hz : Z.PosDef) (hs : 0 ≤ s) :
    (A+s • Z).PosSemidef := ha.add (hz.posSemidef.smul hs)

theorem shifted_cont (ha : A.PosSemidef) (hp : (A+B).PosSemidef)
    (hn : (A-B).PosSemidef) (hz : Z.PosDef) (r : ℝ) :
    ContinuousOn (shifted A B Z) (Icc 0 r) := by
  refine deficit_cont (A:=fun u => A+u • Z) (B:=fun _ => B)
    (continuous_const.add (continuous_id'.smul continuous_const))
    continuous_const (fun _ hx => shift_semidef ha hz hx.1) ?_ ?_
  · intro u hu
    rw [shift_plus]
    exact shift_semidef hp hz hu.1
  · intro u hu
    rw [shift_minus]
    exact shift_semidef hn hz hu.1

theorem UniformAvg.shifted_derivs (m : UniformAvg) (ha : A.PosSemidef)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    HasDerivAt (shifted A B Z) (shiftedSlope A B Z s) s ∧
    HasDerivAt (shiftedSlope A B Z) (m.shiftedCurv A B Z s) s := by
  have ht : s ∈ Ioo (s/2) (s+1) := ⟨by linarith,by linarith⟩
  have pos (X : Sq ι) (hx : X.PosSemidef) (u : ℝ) (hu : u ∈ Icc (s/2) (s+1)) :
      (X+u • Z).PosDef := shift_pos hx hz (by linarith [hu.1])
  have t (X : Sq ι) (hx : X.PosSemidef) := m.entropyTrace_deriv (pos X hx) ht
  have g (X : Sq ι) (hx : X.PosSemidef) := m.gradient_deriv (pos X hx) ht
  constructor
  · have eq : shifted A B Z =
        fun u => (entropyTrace ((A+B)+u • Z) + entropyTrace ((A-B)+u • Z))/2 -
          entropyTrace (A+u • Z) := by
      funext u
      rw [shifted,deficit,shift_plus,shift_minus]
    rw [eq]
    exact (((t _ hp).add (t _ hn)).div_const 2).sub (t _ ha)
  · exact (((g _ hp).add (g _ hn)).div_const 2).sub (g _ ha)

omit [Fintype ι] [DecidableEq ι] in
theorem tilt_minus (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : (A-x • B).PosSemidef := by
  rw [sub_eq_add_neg,← neg_smul]
  exact tilt_semidef hp hn ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem Avg.shifted_cont (v : Avg (-1)) (ha : A.PosSemidef)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) (hz : Z.PosDef) (r : ℝ) :
    ContinuousOn (fun u => v.L (fun x => shifted A (x • B) Z u)) (Icc 0 r) := by
  apply v.continuousOn (F:=fun u x => shifted A (x • B) Z u) isCompact_Icc
  refine deficit_cont (X:=ℝ × ℝ) (s:=Icc 0 r ×ˢ Icc (-1:ℝ) 1) (A:=fun z => A+z.1 • Z) (B:=fun z => z.2 • B)
    (continuous_const.add (continuous_fst.smul continuous_const))
    (continuous_snd.smul continuous_const)
    (fun z hz' => shift_semidef ha hz hz'.1.1) ?_ ?_
  · intro z hv
    rw [shift_plus]
    exact shift_semidef (tilt_semidef hp hn hv.2) hz hv.1.1
  · intro z hv
    rw [shift_minus]
    exact shift_semidef (tilt_minus hp hn hv.2) hz hv.1.1

theorem Avg.shifted_derivs (v : Avg (-1)) (m : UniformAvg) (ha : A.PosSemidef)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    HasDerivAt (fun u => v.L (fun x => shifted A (x • B) Z u))
      (v.L (fun x => shiftedSlope A (x • B) Z s)) s ∧
    HasDerivAt (fun u => v.L (fun x => shiftedSlope A (x • B) Z u))
      (v.L (fun x => m.shiftedCurv A (x • B) Z s)) s := by
  let S := Icc (s/2) (s+1) ×ˢ Icc (-1:ℝ) 1
  have compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have ht : s ∈ Ioo (s/2) (s+1) := ⟨by linarith,by linarith⟩
  have d (u : ℝ) (hu : u ∈ Icc (s/2) (s+1)) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :=
    m.shifted_derivs ha (tilt_semidef hp hn hx) (tilt_minus hp hn hx) hz
      (show 0 < u by linarith [hu.1])
  let P (z : ℝ × ℝ) := (A+z.2 • B)+z.1 • Z
  let N (z : ℝ × ℝ) := (A-z.2 • B)+z.1 • Z
  let O (z : ℝ × ℝ) := A+z.1 • Z
  have cp : Continuous P := (continuous_const.add (continuous_snd.smul continuous_const)).add
    (continuous_fst.smul continuous_const)
  have cn : Continuous N := (continuous_const.sub (continuous_snd.smul continuous_const)).add
    (continuous_fst.smul continuous_const)
  have co : Continuous O := continuous_const.add (continuous_fst.smul continuous_const)
  have ps (z : ℝ × ℝ) (h : z ∈ S) : 0 < z.1 := by linarith [h.1.1]
  have pp (z : ℝ × ℝ) (h : z ∈ S) : (P z).PosDef :=
    shift_pos (tilt_semidef hp hn h.2) hz (ps z h)
  have pn (z : ℝ × ℝ) (h : z ∈ S) : (N z).PosDef :=
    shift_pos (tilt_minus hp hn h.2) hz (ps z h)
  have po (z : ℝ × ℝ) (h : z ∈ S) : (O z).PosDef := shift_pos ha hz (ps z h)
  constructor
  · exact v.hasDerivAt (f:=fun u x => shifted A (x • B) Z u)
      (g:=fun u x => shiftedSlope A (x • B) Z u)
      (fun u hu x hx => (d u hu x hx).1)
      ((((gradient_cont Z cp pp).add (gradient_cont Z cn pn)).div_const 2).sub
        (gradient_cont Z co po)) ht
  · exact v.hasDerivAt (f:=fun u x => shiftedSlope A (x • B) Z u)
      (g:=fun u x => m.shiftedCurv A (x • B) Z u)
      (fun u hu x hx => (d u hu x hx).2)
      ((((m.metric_cont compact cp pp Z).add (m.metric_cont compact cn pn Z)).div_const 2).sub
        (m.metric_cont compact co po Z)) ht

end FormalResearch.Quantum.Erasure
