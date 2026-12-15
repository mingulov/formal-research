import FormalResearch.Quantum.SixNearVal

/-!
# Scaled polynomial expressions

Only multiply unlike layers. This avoids any loss from manipulating
the two positive homogeneous denominators as approximate quantities.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


structure Layer where
  factor : Lens → ℝ
  pos : ∀ l, 0 < factor l

def Layer.mul (a b : Layer) : Layer :=
  ⟨fun l => a.factor l*b.factor l,fun l => mul_pos (a.pos l) (b.pos l)⟩

def paintL : Layer := ⟨fun l => l.readAt (chart leftX leftY 0),fun l => l.left.pos⟩
def paintR : Layer := ⟨fun l => l.readAt (chart rightX rightY 0),fun l => l.right.pos⟩
def blend : Layer := ⟨fun l => l.span^2,fun l => pow_pos l.span_pos 2⟩
abbrev paired := paintL.mul paintR
abbrev finished := paired.mul blend

structure Ink (s : Layer) where
  real : Lens → ℝ
  paint : Paint
  covers : ∀ l, Covers l (s.factor l) (real l) paint

variable {s t : Layer}

instance : Zero (Ink s) :=
  ⟨⟨fun _ => 0,⟨0,0,0⟩,fun l => by
    refine ⟨s.pos l,by simp,?_,?_⟩
    all_goals simp only [Lens.readAt]; rw [val_num]; norm_num⟩⟩

instance : Add (Ink s) := ⟨fun a b =>
  ⟨fun l => a.real l + b.real l,a.paint.add b.paint,fun l => (a.covers l).add (b.covers l)⟩⟩

def Ink.coeff (a : Ink s) (i : ℤ) : Ink s :=
  ⟨fun l => i*a.real l,a.paint.scale i,fun l => (a.covers l).scale i⟩

instance : Neg (Ink s) := ⟨fun a => a.coeff (-1)⟩
instance : Sub (Ink s) := ⟨fun a b => a + -b⟩

def Ink.mix (a : Ink s) (b : Ink t) : Ink (s.mul t) :=
  ⟨fun l => a.real l*b.real l,a.paint.mul b.paint,fun l => (a.covers l).mul (b.covers l)⟩

theorem Ink.real_zero (l : Lens) : (0 : Ink s).real l = 0 := rfl
theorem Ink.real_add (l : Lens) (a b : Ink s) : (a+b).real l = a.real l + b.real l := rfl
theorem Ink.real_coeff (l : Lens) (a : Ink s) (i : ℤ) : (a.coeff i).real l = i*a.real l := rfl
theorem Ink.real_mix (l : Lens) (a : Ink s) (b : Ink t) :
    (a.mix b).real l = a.real l*b.real l := rfl
theorem Ink.real_neg (l : Lens) (a : Ink s) : (-a).real l = -a.real l := by
  change ((-1:ℤ):ℝ)*a.real l = _
  push_cast
  ring
theorem Ink.real_sub (l : Lens) (a b : Ink s) : (a-b).real l = a.real l - b.real l := by
  change a.real l+(-b).real l = _
  rw [real_neg,sub_eq_add_neg]

theorem chart_covers {l : Lens} {f g : Tile} {t v : ℝ} (a : ChartData t v l.x l.y f g)
    (e : l.readAt f + l.readAt g = l.span) (u : l.readAt f ≤ 2+l.x)
    (i : ℕ) (b : i ≤ 8) :
    Covers l (l.readAt (chart f g 0)) (liftAt t v i) ⟨chart f g i,2,1⟩ := by
  refine ⟨a.pos,by norm_num; exact a.size i b,?_,?_⟩
  · norm_num
    exact a.approx i b
  · norm_num
    have h := a.accurate i b
    change 1500000*(l.readAt f+l.readAt g)*
      |l.readAt (chart f g i)-l.readAt (chart f g 0)*liftAt t v i| ≤
      l.readAt f * l.readAt (chart f g 0) at h
    rw [e] at h
    have p : 0 < l.readAt (chart f g 0) := a.pos
    have d := h.trans (mul_le_mul_of_nonneg_right u p.le)
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 1500000) l.span_pos)
    linarith only [d,congrArg (fun z => z*l.readAt (chart f g 0)) l.budget_eq]

def inkL (i : ℕ) (e : i ≤ 8 := by decide) : Ink paintL :=
  ⟨fun l => liftAt l.t l.v i,⟨chart leftX leftY i,2,1⟩,fun l =>
    chart_covers l.left (by
      change val l.x l.y 1 + (l.x+l.y) = 1+l.x+l.y
      rw [val_num]; norm_num; ring)
      (by change val l.x l.y 1 ≤ 2+l.x; rw [val_num]; norm_num; linarith [l.hx]) i e⟩

def inkR (i : ℕ) (e : i ≤ 8 := by decide) : Ink paintR :=
  ⟨fun l => liftAt l.k l.s i,⟨chart rightX rightY i,2,1⟩,fun l =>
    chart_covers l.right (by
      change val l.x l.y 1 + l.x + l.y = 1+l.x+l.y
      rw [val_num]; norm_num)
      (by change val l.x l.y 1 + l.x ≤ 2+l.x; rw [val_num]; norm_num) i e⟩

theorem inkL_real (l : Lens) (i : ℕ) (e : i ≤ 8) :
    (inkL i e).real l = liftAt l.t l.v i := rfl

theorem inkR_real (l : Lens) (i : ℕ) (e : i ≤ 8) :
    (inkR i e).real l = liftAt l.k l.s i := rfl


end FormalResearch.Quantum.Renyi.Lower.Six
