import FormalResearch.Quantum.SixSign

/-!
# Integer representatives of basis vectors and their rotations

The denominators 75 and 120 clear the linear reflection and
the offset metric, respectively. Neither is rounded.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


structure Rod where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def Rod.out (x : Rod) : Offset := ⟨x.a,x.b,x.c,x.d,x.e,x.f⟩
def Rod.turn (x : Rod) : Rod :=
  ⟨210*x.a+6*x.b-105*x.c-15*x.d-15*x.e-9*x.f,
   450*x.a-90*x.b-225*x.c-135*x.d+225*x.e+135*x.f,
   -1200*x.a+40*x.b-225*x.c-15*x.d+225*x.e+15*x.f,
   600*x.a-640*x.b+75*x.c-75*x.d-1275*x.e-165*x.f,
   75*x.c-75*x.d+75*x.e-75*x.f,
   -1800*x.a+680*x.b-225*x.c-15*x.d-825*x.e+105*x.f⟩

def Rod.dot (x y : Rod) : ℤ :=
  3600*x.a*y.a-120*x.a*y.b-120*x.b*y.a+128*x.b*y.b +
    315*(x.c*y.c+x.e*y.e)+45*(x.c*y.d+x.d*y.c+x.e*y.f+x.f*y.e)+27*(x.d*y.d+x.f*y.f)

def rod : ℕ → Rod
  | 0 => ⟨1,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0⟩
  | 4 => ⟨0,0,0,0,1,0⟩
  | _ => ⟨0,0,0,0,0,1⟩

theorem Rod.turn_out (x : Rod) : x.turn.out = (spin x.out).scaled 75 := by
  simp only [Rod.out,Rod.turn,spin,Offset.scaled,Offset.mk.injEq]
  push_cast
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem Rod.dot_out (x y : Rod) : (x.dot y : ℝ) = 120*score x.out y.out := by
  simp only [Rod.dot,Rod.out,score]
  push_cast
  ring

inductive Row where
  | a | b | c | d | e | f | gap | zero | plus | minus

def probe (t : ℝ) (x : Offset) : Row → ℝ
  | .a => x.a
  | .b => x.b
  | .c => x.c
  | .d => x.d
  | .e => x.e
  | .f => x.f
  | .gap => sGap x/2
  | .zero => bend₀ x t / 100
  | .plus => bend₁ x t / 100
  | .minus => bend₂ x t / 100

theorem Tangent.probe {x : Offset} {t : ℝ} (f : Tangent x t) (i : Row) :
    0 ≤ Six.probe t x i := by
  obtain ⟨⟨a,b,c,d,e,g⟩,h,j,k,l⟩ := f
  cases i <;> simp only [Six.probe] <;> linarith

theorem probe_linear (t : ℝ) (x y : Offset) (a b : ℝ) (i : Row) :
    probe t ((x.scaled a).add (y.scaled b)) i = a*probe t x i+b*probe t y i := by
  cases i <;> simp only [probe,sGap,bend₀,bend₁,bend₂,Offset.add,Offset.scaled] <;> ring

def channels {s : Layer} (o t : Ink s) (x : Rod) : Row → Ink s
  | .a => o.coeff (100*x.a)
  | .b => o.coeff (100*x.b)
  | .c => o.coeff (100*x.c)
  | .d => o.coeff (100*x.d)
  | .e => o.coeff (100*x.e)
  | .f => o.coeff (100*x.f)
  | .gap => o.coeff (50*(x.c-x.d+x.e-x.f))
  | .zero => o.coeff (30*x.a-2*x.b+3*x.f) + t.coeff (60*x.a-30*x.c-6*x.d)
  | .plus => o.coeff (90*x.a-6*x.b-15*x.e-x.f) + t.coeff (180*x.a-45*x.c-3*x.d)
  | .minus => o.coeff (30*x.a-2*x.b+15*x.e+33*x.f) + t.coeff (60*x.a-75*x.c-21*x.d)

theorem channels_real {s : Layer} {o t : Ink s} {l : Lens} (h : o.real l = 1)
    (x : Rod) (i : Row) : (channels o t x i).real l = 100*probe (t.real l) x.out i := by
  cases i <;> simp only [channels,Ink.real_add,Ink.real_coeff,h,probe,sGap,
    bend₀,bend₁,bend₂,Rod.out] <;> push_cast <;> ring


end FormalResearch.Quantum.Renyi.Lower.Six
