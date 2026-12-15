import FormalResearch.Quantum.SevenInteger

/-!
# Linear combinations of separable row products

All cap rows use the same seven coordinates, including tv and vA.
The phase payment is an extra four nonnegative products.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


def capChannels {s : Layer} (o t v A B tv av : Ink s) : Row → Ink s
  | .a => A.coeff 3000
  | .b => B.coeff 3000
  | .c => o.coeff 48000
  | .d => t.coeff 48000
  | .e => (o-t).coeff 12000
  | .f => 0
  | .g => (o-t).coeff 12000
  | .fixedA => 0
  | .fixedB => o.coeff 24000
  | .zero => (o-t).coeff 96 - v.coeff 4320 + A.coeff 324 - B.coeff 108 -
      tv.coeff 1440 + av.coeff 1080
  | .plus => (t-o).coeff 96 + v.coeff 160 + A.coeff 36 - B.coeff 12 +
      tv.coeff 480 + av.coeff 120
  | .minus => (t-o).coeff 1296 - v.coeff 1280 + A.coeff 576 - B.coeff 192 +
      tv.coeff 3840 + av.coeff 1920
  | .tail => (t-o).coeff 144 - v.coeff 1280 + A.coeff 144 - B.coeff 48 + av.coeff 480

def leftCap := capChannels (inkL 0) (inkL 1) (inkL 2) (inkL 3) (inkL 4) (inkL 5) (inkL 6)
def rightCap := capChannels (inkR 0) (inkR 1) (inkR 2) (inkR 3) (inkR 4) (inkR 5) (inkR 6)

set_option maxHeartbeats 1300000 in
theorem left_cap_real (l : Lens) (i : Row) :
    (leftCap i).real l = 3000*probe l.v (cap l.t l.v) i := by
  cases i <;> simp only [leftCap,capChannels,Ink.real_add,Ink.real_sub,Ink.real_zero,
    Ink.real_coeff,inkL_real,liftAt,probe,gramA,gramB,bend₀,bend₁,bend₂,bend₃,
    cap,tip] <;> push_cast <;> ring

set_option maxHeartbeats 1300000 in
theorem right_cap_real (l : Lens) (i : Row) :
    (rightCap i).real l = 3000*probe l.s (cap l.k l.s) i := by
  cases i <;> simp only [rightCap,capChannels,Ink.real_add,Ink.real_sub,Ink.real_zero,
    Ink.real_coeff,inkR_real,liftAt,probe,gramA,gramB,bend₀,bend₁,bend₂,bend₃,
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
    {t v : ℝ} {a b : Offset} (f : ∀ i, (x i).real l = 3000*probe t a i)
    (g : ∀ i, (y i).real l = 3000*probe v b i) (w : List Link) :
    (multiplex x y w).real l = 9000000*composeRows l t v a b w := by
  induction w with
  | nil => simp only [multiplex,Ink.real_zero,composeRows,mul_zero]
  | cons h w ih =>
    rw [multiplex,Ink.real_add,Ink.real_mix,Ink.real_mix,f,g,ih,composeRows]
    rw [show h.weight.ink.real l = h.weight.real l by rfl]
    ring

def mesh (l : Lens) (t v : ℝ) (w : List Link) (x y : Offset) :=
  composeRows l t v x y w / 100000000000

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

def costDials := Dials.mk 21875000000 21875000000 21875000000 21875000000 21875000000 21875000000

def charged (w : List Link) :=
  ⟨.f,.f,costDials⟩ :: ⟨.f,.g,costDials⟩ :: ⟨.g,.f,costDials⟩ :: ⟨.g,.g,costDials⟩ :: w

theorem cost_value (l : Lens) : costDials.real l = 21875000000 := by
  unfold costDials Dials.real Dials.value
  rw [div_eq_iff (pow_pos l.span_pos 2).ne']
  norm_num [Lens.span]
  ring

theorem mesh_pay (l : Lens) {t v : ℝ} {x y : Offset}
    (f : Tangent x t) (g : Tangent y v) (w : List Link) : pay x y ≤ mesh l t v (charged w) x y := by
  have u := mesh_nonneg l f g w
  simp only [mesh,charged,composeRows,probe,cost_value,pay] at u ⊢
  linarith only [u]


end FormalResearch.Quantum.Renyi.Lower.Seven
