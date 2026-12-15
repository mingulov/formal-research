import FormalResearch.Quantum.SixInteger

/-!
# Linear combinations of separable row products

Even the unused last row of the reflected cap can be encoded
as a linear combination of the two preceding rows and 1−t.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def capChannels {s : Layer} (o t A B g h : Ink s) : Row → Ink s
  | .a => A.coeff 100
  | .b => B.coeff 100
  | .c => o.coeff 800
  | .d => t.coeff 800
  | .e => 0
  | .f => (o-t).coeff 800
  | .gap => 0
  | .zero => g.coeff 100
  | .plus => h.coeff 100
  | .minus => g.coeff 400 - h.coeff 100 + (o-t).coeff 160

def leftCap := capChannels (inkL 0) (inkL 1) (inkL 3) (inkL 4) (inkL 5) (inkL 6)
def rightCap := capChannels (inkR 0) (inkR 1) (inkR 3) (inkR 4) (inkR 5) (inkR 6)

theorem left_cap_real (l : Lens) (i : Row) :
    (leftCap i).real l = 100*probe l.v (cap l.t l.v) i := by
  cases i <;> simp only [leftCap,capChannels,Ink.real_add,Ink.real_sub,Ink.real_zero,
    Ink.real_coeff,inkL_real,liftAt,extra0,extra1,probe,sGap,bend₀,bend₁,bend₂,
    cap,tip] <;> push_cast <;> ring

theorem right_cap_real (l : Lens) (i : Row) :
    (rightCap i).real l = 100*probe l.s (cap l.k l.s) i := by
  cases i <;> simp only [rightCap,capChannels,Ink.real_add,Ink.real_sub,Ink.real_zero,
    Ink.real_coeff,inkR_real,liftAt,extra0,extra1,probe,sGap,bend₀,bend₁,bend₂,
    cap,tip] <;> push_cast <;> ring

structure Link where
  i : Row
  j : Row
  weight : Dials

def composeRows (l : Lens) (t v : ℝ) (x y : Offset) : List Link → ℝ
  | [] => 0
  | a::w => (probe t x a.i * probe v y a.j)*a.weight.real l + composeRows l t v x y w

def multiplex (x : Row → Ink paintL) (y : Row → Ink paintR) : List Link → Ink finished
  | [] => 0
  | a::w => ((x a.i).mix (y a.j)).mix a.weight.ink + multiplex x y w

theorem multiplex_real {l : Lens} {x : Row → Ink paintL} {y : Row → Ink paintR}
    {t v : ℝ} {a b : Offset} (f : ∀ i, (x i).real l = 100*probe t a i)
    (g : ∀ i, (y i).real l = 100*probe v b i) (w : List Link) :
    (multiplex x y w).real l = 10000*composeRows l t v a b w := by
  induction w with
  | nil => simp only [multiplex,Ink.real_zero,composeRows,mul_zero]
  | cons h w ih =>
    rw [multiplex,Ink.real_add,Ink.real_mix,Ink.real_mix,f,g,ih,composeRows]
    rw [show h.weight.ink.real l = h.weight.real l by rfl]
    ring

def mesh (l : Lens) (t v : ℝ) (w : List Link) (x y : Offset) :=
  composeRows l t v x y w / 100000000

theorem mesh_linear (l : Lens) (t v : ℝ) (w : List Link) : LinearPair (mesh l t v w) := by
  induction w with
  | nil =>
    constructor <;> intros <;> simp [mesh,composeRows]
  | cons h w ih =>
    constructor
    · intro x y z a b
      have g := ih.left x y z a b
      simp only [mesh,composeRows,probe_linear] at g ⊢
      linarith only [g]
    · intro x y z a b
      have g := ih.right x y z a b
      simp only [mesh,composeRows,probe_linear] at g ⊢
      linarith only [g]

theorem mesh_nonneg (l : Lens) {t v : ℝ} {x y : Offset}
    (f : Tangent x t) (g : Tangent y v) (w : List Link) : 0 ≤ mesh l t v w x y := by
  unfold mesh
  apply div_nonneg _ (by norm_num)
  induction w with
  | nil => exact le_rfl
  | cons h w ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg (f.probe _) (g.probe _)) (h.weight.nonneg l)) ih


end FormalResearch.Quantum.Renyi.Lower.Six
