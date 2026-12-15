import FormalResearch.Quantum.SevenSign

/-!
# Integer representatives of basis vectors and their rotations

The denominators 45 and 120 clear the linear reflection and
the offset metric, respectively. Neither is rounded.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


structure Rod where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def Rod.out (x : Rod) : Offset := ⟨x.a,x.b,x.c,x.d,x.e,x.f,x.g⟩
def Rod.turn (x : Rod) : Rod :=
  ⟨168*x.a+24*x.b-70*x.c-30*x.d-24*x.e-12*x.f-48*x.g,
   216*x.a-72*x.b-90*x.c-90*x.d+72*x.e+36*x.f+144*x.g,
   -1152*x.a+144*x.b-195*x.c-45*x.d-144*x.e+468*x.f+252*x.g,
   432*x.a-864*x.b+45*x.c-45*x.d+144*x.e-828*x.f-612*x.g,
   -396*x.a+252*x.b-60*x.c+288*x.e-36*x.f-144*x.g,
   45*x.c-45*x.d+180*x.f-180*x.g,
   -396*x.a+252*x.b-15*x.c-45*x.d-72*x.e-216*x.f+36*x.g⟩

def Rod.dot (x y : Rod) : ℤ :=
  4032*x.a*y.a-504*(x.a*y.b+x.b*y.a)+1008*x.b*y.b +
  245*x.c*y.c+105*(x.c*y.d+x.d*y.c+x.d*y.d) +
  252*x.e*y.e-84*(x.e*y.f+x.f*y.e)+84*(x.e*y.g+x.g*y.e) +
  588*(x.f*y.f+x.g*y.g)+252*(x.f*y.g+x.g*y.f)

def rod : ℕ → Rod
  | 0 => ⟨1,0,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0,0⟩
  | 4 => ⟨0,0,0,0,1,0,0⟩
  | 5 => ⟨0,0,0,0,0,1,0⟩
  | _ => ⟨0,0,0,0,0,0,1⟩

theorem Rod.turn_out (x : Rod) : x.turn.out = (spin x.out).scaled 45 := by
  simp only [Rod.out,Rod.turn,spin,Offset.scaled,Offset.mk.injEq]
  push_cast
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem Rod.dot_out (x y : Rod) : (x.dot y : ℝ) = 120*score x.out y.out := by
  simp only [Rod.dot,Rod.out,score]
  push_cast
  ring

inductive Row where
  | a | b | c | d | e | f | g | fixedA | fixedB | zero | plus | minus | tail

def probe (t : ℝ) (x : Offset) : Row → ℝ
  | .a => x.a
  | .b => x.b
  | .c => x.c
  | .d => x.d
  | .e => x.e
  | .f => x.f
  | .g => x.g
  | .fixedA => gramA x/2
  | .fixedB => gramB x/2
  | .zero => bend₀ x t / 3000
  | .plus => bend₁ x t / 3000
  | .minus => bend₂ x t / 3000
  | .tail => bend₃ x t / 3000

theorem Tangent.probe {x : Offset} {t : ℝ} (f : Tangent x t) (i : Row) :
    0 ≤ Seven.probe t x i := by
  obtain ⟨⟨a,b,c,d,e,g,h⟩,j,k,l,m,n,o⟩ := f
  cases i <;> simp only [Seven.probe] <;> linarith

set_option maxHeartbeats 800000 in
theorem probe_linear (t : ℝ) (x y : Offset) (a b : ℝ) (i : Row) :
    probe t ((x.scaled a).add (y.scaled b)) i = a*probe t x i+b*probe t y i := by
  cases i <;> simp only [probe,gramA,gramB,bend₀,bend₁,bend₂,bend₃,Offset.add,Offset.scaled] <;> ring

def channels {s : Layer} (o t : Ink s) (x : Rod) : Row → Ink s
  | .a => o.coeff (3000*x.a)
  | .b => o.coeff (3000*x.b)
  | .c => o.coeff (3000*x.c)
  | .d => o.coeff (3000*x.d)
  | .e => o.coeff (3000*x.e)
  | .f => o.coeff (3000*x.f)
  | .g => o.coeff (3000*x.g)
  | .fixedA => o.coeff (375*x.c-375*x.d-3000*x.e+1500*x.g)
  | .fixedB => o.coeff (1500*x.c-1500*x.f)
  | .zero => o.coeff (324*x.a-108*x.b+48*x.e-96*x.f-24*x.g) +
      t.coeff (1080*x.a-270*x.c-90*x.d)
  | .plus => o.coeff (36*x.a-12*x.b-48*x.e+96*x.f+24*x.g) +
      t.coeff (120*x.a+10*x.c+30*x.d)
  | .minus => o.coeff (576*x.a-192*x.b+15*x.c-15*x.d+132*x.e-384*x.f-516*x.g) +
      t.coeff (1920*x.a-80*x.c+240*x.d)
  | .tail => o.coeff (144*x.a-48*x.b-12*x.e+24*x.f-24*x.g) + t.coeff (480*x.a-80*x.c)

set_option maxHeartbeats 800000 in
theorem channels_real {s : Layer} {o t : Ink s} {l : Lens} (h : o.real l = 1)
    (x : Rod) (i : Row) : (channels o t x i).real l = 3000*probe (t.real l) x.out i := by
  cases i <;> simp only [channels,Ink.real_add,Ink.real_coeff,h,probe,gramA,gramB,
    bend₀,bend₁,bend₂,bend₃,Rod.out] <;> push_cast <;> ring


end FormalResearch.Quantum.Renyi.Lower.Seven
