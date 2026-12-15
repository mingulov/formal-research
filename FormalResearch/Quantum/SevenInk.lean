import FormalResearch.Quantum.SevenNearVal

/-!
# Scaled polynomial expressions

Only multiply unlike layers. This avoids any loss from manipulating
the two positive homogeneous denominators as approximate quantities.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


open Six (Paint)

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

def initial (f g : Tile) (i : ℕ) : Paint :=
  ⟨chart f g i,if i=0 then 1 else 13,if i=0 then 0 else 1⟩

theorem chart_covers {l : Lens} {f g : Tile} {t v : ℝ} (a : ChartData t v l.x l.y f g)
    (e : l.readAt f + l.readAt g = l.span) (u : 0 ≤ l.readAt f) (w : 0 ≤ l.readAt g)
    (c : l.readAt g ≤ 2+l.x) (i : ℕ) (b : i ≤ 8) :
    Covers l (l.readAt (chart f g 0)) (liftAt t v i) (initial f g i) := by
  have p : 0 < l.readAt (chart f g 0) := a.pos
  by_cases z : i=0
  · subst i
    refine ⟨p,?_,?_,?_⟩ <;> simp [initial,liftAt,abs_of_pos p]
  refine ⟨p,?_,?_,?_⟩
  · simp only [initial,z,↓reduceIte,Nat.cast_ofNat]
    exact a.size i b
  · simp only [initial,z,↓reduceIte,Nat.cast_ofNat]
    exact a.approx i b
  · simp only [initial,z,↓reduceIte,Nat.cast_one,one_mul]
    have h := a.accurate i b
    change 500000000*(l.readAt f+l.readAt g)^2*
      |l.readAt (chart f g i)-l.readAt (chart f g 0)*liftAt t v i| ≤
      l.readAt f * l.readAt g * l.readAt (chart f g 0) at h
    rw [e] at h
    have d := h.trans (mul_le_mul_of_nonneg_right (l.spend e u w c) p.le)
    apply le_of_mul_le_mul_left _
      (mul_pos (by norm_num : (0:ℝ) < 500000000) (pow_pos l.span_pos 2))
    linarith only [d,congrArg (fun z => z*l.span*l.readAt (chart f g 0)) l.budget_eq]

def inkL (i : ℕ) (e : i ≤ 8 := by decide) : Ink paintL :=
  ⟨fun l => liftAt l.t l.v i,initial leftX leftY i,fun l =>
    chart_covers l.left (by
      change l.x+l.y + val l.x l.y 1 = 1+l.x+l.y
      rw [val_num]; norm_num; ring) (add_nonneg l.hx l.hy)
      (by change 0 ≤ val l.x l.y 1; rw [val_num]; norm_num)
      (by change val l.x l.y 1 ≤ 2+l.x; rw [val_num]; norm_num; linarith [l.hx]) i e⟩

def inkR (i : ℕ) (e : i ≤ 8 := by decide) : Ink paintR :=
  ⟨fun l => liftAt l.k l.s i,initial rightX rightY i,fun l =>
    chart_covers l.right (by
      change l.y + (val l.x l.y 1 + l.x) = 1+l.x+l.y
      rw [val_num]; norm_num; ring) l.hy
      (by change 0 ≤ val l.x l.y 1 + l.x; rw [val_num]; norm_num; linarith [l.hx])
      (by change val l.x l.y 1 + l.x ≤ 2+l.x; rw [val_num]; norm_num) i e⟩

theorem inkL_real (l : Lens) (i : ℕ) (e : i ≤ 8) :
    (inkL i e).real l = liftAt l.t l.v i := rfl

theorem inkR_real (l : Lens) (i : ℕ) (e : i ≤ 8) :
    (inkR i e).real l = liftAt l.k l.s i := rfl


end FormalResearch.Quantum.Renyi.Lower.Seven
